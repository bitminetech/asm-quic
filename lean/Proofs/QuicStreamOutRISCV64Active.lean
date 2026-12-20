import Proofs.QuicStreamOutGuard
import Proofs.QuicStreamOutRISCV64GuardSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (Condition)
variable {i j n : Nat}

structure Active (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (i n : Nat) : Prop where
  atSite : At (a := a) l t i
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  packet : HasWord t 21 (a.b.packet)
  stream : HasWord t 18 (a.b.stream)
  connection : HasWord t 9 (a.b.connection)
  cursor : HasWord t 19 (a.b.atByte n)
  limit : HasWord t 20 (a.b.limit)
  slot : HasWord t 23 (a.b.q.slot.toBitVec.setWidth 64)
  report : HasWord t 26 (a.b.report)
  space : HasWord t 24 (a.b.request+16)
  start : HasWord t 27 (a.b.cursor)

theorem Primed.active (h : Primed (l := l) a s) : Active l a s 88 0 := by
  refine ⟨h.atSite,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.slot,h.report,h.space,h.start⟩
  simpa [Buffers.atByte] using h.cursor

def guardEntry : Control → Nat
  | .reset => 88
  | .stop => 290
  | .credit => 456

def guardExit (c : Control) : Action → Nat
  | .skip => match c with
    | .reset => 290
    | .stop => 456
    | .credit => 638
  | .clear => 622
  | .gate => match c with
    | .reset => 110
    | .stop => 312
    | .credit => 490

def guardWord (b : Buffers) (s : RAMMachine) (a : Invocation) :=
  mappedBytes (mapping a s) (b.stream+48) 8

theorem Primed.flags (e : Loaded l a) (h : Primed (l := l) a s) :
    guardWord a.b s a = a.b.flags.toBitVec := by
  have fit : (a.b.stream+48).toNat+8 ≤ 2^64 :=
    Quic.StreamFree.Registered.subvalid e.geometry.state e.geometry.flagRange.1
  unfold guardWord
  apply (mappedWord fit (a := a) (s := s) rfl).trans
  exact h.bank.flags e.geometry e.fields (mappedWord fit rfl)

variable {base v dest : Address} {d off : Nat}

theorem Active.skipNext (h : Active l a s i n)
    (next : At (a := a) l (skipStep base off s) j) :
    Active l a (skipStep base off s) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact skip_keeps h.sp (by decide) (by decide)
  · exact skip_keeps h.arena (by decide) (by decide)
  · exact skip_keeps h.packet (by decide) (by decide)
  · exact skip_keeps h.stream (by decide) (by decide)
  · exact skip_keeps h.connection (by decide) (by decide)
  · exact skip_keeps h.cursor (by decide) (by decide)
  · exact skip_keeps h.limit (by decide) (by decide)
  · exact skip_keeps h.slot (by decide) (by decide)
  · exact skip_keeps h.report (by decide) (by decide)
  · exact skip_keeps h.space (by decide) (by decide)
  · exact skip_keeps h.start (by decide) (by decide)

theorem Active.jumpNext (h : Active l a s i n)
    (next : At (a := a) l (jumpStep base off s dest) j) :
    Active l a (jumpStep base off s dest) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact jump_keeps h.sp (by decide) (by decide)
  · exact jump_keeps h.arena (by decide) (by decide)
  · exact jump_keeps h.packet (by decide) (by decide)
  · exact jump_keeps h.stream (by decide) (by decide)
  · exact jump_keeps h.connection (by decide) (by decide)
  · exact jump_keeps h.cursor (by decide) (by decide)
  · exact jump_keeps h.limit (by decide) (by decide)
  · exact jump_keeps h.slot (by decide) (by decide)
  · exact jump_keeps h.report (by decide) (by decide)
  · exact jump_keeps h.space (by decide) (by decide)
  · exact jump_keeps h.start (by decide) (by decide)

theorem Active.regNext (h : Active l a s i n)
    (next : At (a := a) l (regStep base off s d v) j)
    (safe : d ∈ [5,6,7,10,11,12,13,14,15,16,17,28,29,30,31]) :
    Active l a (regStep base off s d v) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.sp.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.arena.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.packet.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.stream.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.connection.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.cursor.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.limit.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.slot.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.report.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.space.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.start.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

variable {origin : RAMMachine}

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

theorem andi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ANDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v &&& sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_andi {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 12)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .ITYPE (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .ANDI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v &&& sign_extend (m := 64) imm)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andi _ imm _ dst v writes (stage_reads _ _ _ _ known has)

theorem andReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .AND).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x &&& y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_and {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .AND)) :
    let t := regStep load.actualEntry off s dst (x &&& y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact andReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)

theorem upperBit (e : Loaded l a) (h : At (a := a) l s 462) :
    Runs a [observe (address l.actualEntry 462) 462 s] s
        (regStep l.actualEntry 462 s 31 4096) ∧
      At (a := a) l (regStep l.actualEntry 462 s 31 4096) 464 := by
  apply one_reg e h (by decide +kernel) (inst462 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (1,r 31))) =
      .UTYPE (1,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

end Quic.StreamOut.RISCV64
