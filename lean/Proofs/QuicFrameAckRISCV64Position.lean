import Proofs.QuicFrameAckSpaceLink
import Proofs.QuicFrameAckRISCV64Truncated
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64ResultSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def positionLog (b : Buffers) : List Event :=
  [⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 484,fetchWidth (address b.entry 484) 484,[]⟩,
   ⟨address b.entry 488,fetchWidth (address b.entry 488) 488,[]⟩]

theorem positionScope (e : Loaded l a) : Scoped .linuxRV a.b (positionLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 536;have := (fw 482).2;omega) (fw 482).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 232,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by change 484 + _ ≤ 536;have := (fw 484).2;omega) (fw 484).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by change 488 + _ ≤ 536;have := (fw 488).2;omega) (fw 488).1 noAccess) ?_
  exact .empty

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x - y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {origin : RAMMachine} {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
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


theorem returnPosition {origin : RAMMachine} (e : Loaded l a) (h : AtResult (origin := origin) l a s 482) {next err : Address}
    (cur : HasWord s 18 (a.b.packet+next))
    (code : HasWord s 11 err) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((positionLog a.b ++ (resultLog a.b ++ restoreLog a.b)).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) next err := by
  have g := e.geometry
  have p0 := h.pc
  have pkt : wordAt (bytes a s) (cell .linuxRV a.b 232) = a.b.packet :=
    h.bank.value _ _ (by simp [held])
  have al : canRead a.b (cell .linuxRV a.b 232) 8 :=
    ⟨by decide,g.cellAlign (d := 232) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide))))))⟩
  have val : mappedBytes (mapping a s) (cell .linuxRV a.b 232) 8 = a.b.packet :=
    (mappedWord (g.frameFit (d := 232) (by decide)) rfl).trans pkt
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 6) (by decide +kernel)
    (inst482 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 232 rfl (cell .linuxRV a.b 232) rfl al (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 482 s 6 a.b.packet
  change At (origin := origin) (a := a) l u1 484 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 482,
    fetchWidth (address l.actualEntry 482) 482,[(.read,reg s .x2+232,8)]⟩] s u1 at r0
  have sp : reg s .x2 = a.b.fp .linuxRV := by
    have key : s.regs.get? .x2 = some (a.b.fp .linuxRV) := h.sp
    simp [reg,key]
  rw [← e.located.entry,sp] at r0
  have h1 : HasWord u1 6 a.b.packet := word_set (validReg _ (by decide)) _
  have c1 : HasWord u1 18 (a.b.packet+next) := cur.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_sub e p1 (lhs := 18) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst484 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ c1 h1 rfl
  rw [BitVec.add_comm a.b.packet next,BitVec.add_sub_cancel] at mv1 p2
  let u2 := regStep l.actualEntry 484 u1 5 next
  change At (origin := origin) (a := a) l u2 488 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 484,
    fetchWidth (address l.actualEntry 484) 484,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  obtain ⟨mv2,p3⟩ := one_jal e p2 (dest := 494) (by decide +kernel)
    (inst488 u2 (e.controls _ p2.frame).2.1) 6 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let u3 := jumpStep l.actualEntry 488 u2 (address l.actualEntry 494)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 488,
    fetchWidth (address l.actualEntry 488) 488,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have ready : AtResult (origin := origin) l a u3 494 := by
    refine ⟨p3,?_,h.bank⟩
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact h.sp
  have low : HasWord u2 5 next := word_set (validReg _ (by decide)) _
  have high : HasWord u3 11 err := by
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact code
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready (jump_keeps low (by decide) (by decide)) high c
  have path : Path engine .linuxRV a.b (positionLog a.b) s u3 := r0.append (r1.append (r2))
  rw [List.map_append]
  exact ⟨t,(Route.block path (positionScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.RISCV64
