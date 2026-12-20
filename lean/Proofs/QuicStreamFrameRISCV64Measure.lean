import Proofs.QuicStreamFrameRoom
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RoomSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {origin : RAMMachine}

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x - y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (origin := origin) (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem bltu_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BLTU).run s = .ok (.Retire_Success ())
      (if decide (lhs.toNat < rhs.toNat) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = _
    simp
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE,run_bind,left,right,cmd,h,run_pure,run_read s .PC pc atPC,
      dest,jump,RETIRE_SUCCESS]

theorem one_bltu {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off target lhs rhs : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (imm : BitVec 13) (x y : Address)
    (lknown : ReadableReg lhs) (rknown : ReadableReg rhs) (lword : HasWord s lhs x) (rword : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .BTYPE (imm, r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs), .BLTU))
    (dest : address load.actualEntry off + sign_extend (m := 64) imm = address load.actualEntry target)
    (even : target % 2 = 0) :
    let t := if decide (x.toNat < y.toNat) then jumpStep load.actualEntry off s (address load.actualEntry target)
      else skipStep load.actualEntry off s
    let next := if decide (x.toNat < y.toNat) then target else off + instructionWidth off
    Runs a [observe (address load.actualEntry off) off s] s t ∧ At (origin := origin) (a := a) load t next := by
  let st := stage load.actualEntry off s
  have f := h.frame.next (address load.actualEntry off + BitVec.ofNat 64 (instructionWidth off))
  have compressed := (entry.controls st f).2.1
  have pc : st.regs.get? .PC = some (address load.actualEntry off) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have effect := bltu_effect st _ _ _ _ imm _ _ pc
    (stage_reads _ _ lhs _ lknown lword) (stage_reads _ _ rhs _ rknown rword)
    dest (address_aligned entry target even) compressed
  by_cases taken : decide (x.toNat < y.toNat)
  · simp only [taken, if_true] at effect ⊢
    obtain ⟨ran, pc, fr⟩ := one_jump entry h site dec _ (by unfold executeLeaf; rw [encoding]; exact effect)
    exact ⟨ran, ⟨pc, fr⟩⟩
  · simp only [taken, if_false] at effect ⊢
    exact one_skip entry h site dec (by unfold executeLeaf; rw [encoding]; exact effect)

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem Active.savedNext {i off j d : Nat} {base v : Address} (h : Active l a s i)
    (next : At (a := a) l (regStep base off s d v) j origin)
    (safe : d = 22 ∨ d = 24) : Active l a (regStep base off s d v) j := by
  rcases safe with rfl|rfl <;>
    exact ⟨next.reset,h.bank,h.sp.regKeep (by decide),h.arena.regKeep (by decide),
      h.stream.regKeep (by decide),h.request.regKeep (by decide),h.packet.regKeep (by decide),
      h.output.regKeep (by decide),h.report.regKeep (by decide)⟩

def measureLog (b : Buffers) : List Event :=
  [⟨address b.entry 138,fetchWidth (address b.entry 138) 138,[(.read,localPtr .linuxRV b 8,8)]⟩,
   ⟨address b.entry 140,fetchWidth (address b.entry 140) 140,[(.read,localPtr .linuxRV b 24,8)]⟩,
   ⟨address b.entry 142,fetchWidth (address b.entry 142) 142,[]⟩,
   ⟨address b.entry 144,fetchWidth (address b.entry 144) 144,[]⟩]

theorem measureScope (e : Loaded l a) : Scoped .linuxRV a.b (measureLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 138)
    (by change 138 + _ ≤ 424;have := (fw 138).2;omega) (fw 138).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 8,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 8) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 8) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by change 140 + _ ≤ 424;have := (fw 140).2;omega) (fw 140).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 24,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 24) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 24) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 142)
    (by change 142 + _ ≤ 424;have := (fw 142).2;omega) (fw 142).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by change 144 + _ ≤ 424;have := (fw 144).2;omega) (fw 144).1 noAccess) ?_
  exact .empty

theorem measure (e : Loaded l a) {fit : representable a.b.q} (h : Active l a s 138)
    (id : Encoded .linuxRV a.b fit .streamID (bytes a s))
    (offset : Encoded .linuxRV a.b fit .streamOffset (bytes a s)) :
    ∃ t, Path engine .linuxRV a.b (measureLog a.b) s t ∧
      Active l a t 146 ∧ HasWord t 22 (headerWord a.b.q fit) ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have access8 : canRead a.b (localPtr .linuxRV a.b 8) 8 :=
    ⟨by decide,g.localAlign (off := 8) (by decide) (by decide),
      .inr (.inr (.inr (.inr (g.localInside (off := 8) (by decide) (by decide)))))⟩
  have word8 : mappedBytes (mapping a s) (localPtr .linuxRV a.b 8) 8 = widthWord a.b.q fit .streamID :=
    (mappedWord (Field.streamID.widthValid g) rfl).trans id.size
  obtain ⟨r8,p1⟩ := one_load8 e h.pc (src := 2) (dst := 22) (by decide +kernel)
    (inst138 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 120 rfl (localPtr .linuxRV a.b 8) rfl access8
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [word8] at r8 p1
  let u := regStep l.actualEntry 138 s 22 (widthWord a.b.q fit .streamID)
  change At (origin := s) (a := a) l u 140 at p1
  have a1 : Active l a u 140 := h.savedNext p1 (.inl rfl)
  have value8 : HasWord u 22 (widthWord a.b.q fit .streamID) := word_set (validReg _ (by decide)) _
  have path8 := r8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 138,fetchWidth (address l.actualEntry 138) 138,
    [(.read,reg s .x2+120,8)]⟩] s u at path8
  rw [reg2 h.sp] at path8
  have access24 : canRead a.b (localPtr .linuxRV a.b 24) 8 :=
    ⟨by decide,g.localAlign (off := 24) (by decide) (by decide),
      .inr (.inr (.inr (.inr (g.localInside (off := 24) (by decide) (by decide)))))⟩
  have word24 : mappedBytes (mapping a u) (localPtr .linuxRV a.b 24) 8 = widthWord a.b.q fit .streamOffset :=
    (mappedWord (Field.streamOffset.widthValid g) rfl).trans offset.size
  obtain ⟨r24,p2⟩ := one_load8 e p1 (src := 2) (dst := 5) (by decide +kernel)
    (inst140 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ a1.sp 136 rfl (localPtr .linuxRV a.b 24) rfl access24
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [word24] at r24 p2
  let v := regStep l.actualEntry 140 u 5 (widthWord a.b.q fit .streamOffset)
  change At (origin := s) (a := a) l v 142 at p2
  have a2 : Active l a v 142 := a1.regNext p2 (by decide)
  have value24 : HasWord v 5 (widthWord a.b.q fit .streamOffset) := word_set (validReg _ (by decide)) _
  have path24 := r24.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 140,fetchWidth (address l.actualEntry 140) 140,
    [(.read,reg u .x2+136,8)]⟩] u v at path24
  rw [reg2 a1.sp] at path24
  have lhs : HasWord v 22 (widthWord a.b.q fit .streamID) := value8.regKeep (by decide)
  obtain ⟨add,p3⟩ := one_add e p2 (lhs := 22) (rhs := 5) (dst := 22) (by decide +kernel)
    (inst142 v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) _ _ lhs value24 rfl
  let sum := widthWord a.b.q fit .streamID + widthWord a.b.q fit .streamOffset
  let w := regStep l.actualEntry 142 v 22 sum
  change At (origin := s) (a := a) l w 144 at p3
  have a3 : Active l a w 144 := a2.savedNext p3 (.inl rfl)
  have both : HasWord w 22 sum := word_set (validReg _ (by decide)) _
  obtain ⟨inc,p4⟩ := one_addi e p3 (src := 22) (dst := 22) (by decide +kernel)
    (inst144 w (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ both 3 rfl
  let t := regStep l.actualEntry 144 w 22 (sum+3)
  change At (origin := s) (a := a) l t 146 at p4
  have size : HasWord t 22 (sum+3) := word_set (validReg _ (by decide)) _
  rw [measureLog,e.located.entry]
  refine ⟨t,path8.append (path24.append (add.path.append inc.path)),a3.savedNext p4 (.inl rfl),?_,rfl⟩
  rw [← headerSum];exact size

end Quic.StreamFrame.RISCV64
