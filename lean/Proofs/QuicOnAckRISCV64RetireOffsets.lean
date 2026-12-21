import Proofs.QuicOnAckRISCV64InspectRecord
import Proofs.QuicOnAckRISCV64RemoveSites

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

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


private theorem offset_cancel (x y : Address) : (x+y)-x = y := by
  rw [BitVec.add_comm,BitVec.add_sub_cancel]

def offsetsLog (b : Buffers) : List Event :=
  [⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩,
   ⟨address b.entry 434,fetchWidth (address b.entry 434) 434,[]⟩]

theorem offsetsScope (e : Loaded l a) : Scoped .linuxRV a.b (offsetsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 430)
    (by change 430 + _ ≤ 752;have := (fw 430).2;omega) (fw 430).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 434)
    (by change 434 + _ ≤ 752;have := (fw 434).2;omega) (fw 434).1 noAccess) ?_
  exact .empty

theorem offsets (e : Loaded l a) (h : Indexed l a q k m u z n s 430)
    (ptr : HasWord s 10 (a.b.arena+v)) :
    ∃ t, Path engine .linuxRV a.b (offsetsLog a.b) s t ∧
      Indexed l a q k m u z n t 438 ∧ HasWord t 5 (BitVec.ofNat 64 a.b.conn) ∧
      HasWord t 10 v := by
  have act := h.sweep.active
  let u0 := s
  have p0 := act.atSite
  have sub : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := offset_cancel _ _
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst430 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ act.connection act.arena rfl
  rw [sub] at mv0 p1
  let u1 := regStep l.actualEntry 430 u0 5 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) l u1 434 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 430,
    fetchWidth (address l.actualEntry 430) 430,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have addr : HasWord u1 10 (a.b.arena+v) := ptr.regKeep (by decide)
  have arena : HasWord u1 25 a.b.arena := act.arena.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_sub e p1 (lhs := 10) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst434 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ addr arena rfl
  rw [offset_cancel] at mv1 p2
  let u2 := regStep l.actualEntry 434 u1 10 (v)
  change At (a := a) l u2 438 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 434,
    fetchWidth (address l.actualEntry 434) 434,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (v) := word_set (validReg _ (by decide)) _
  refine ⟨u2,r0.append r1,⟨⟨⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,h1.regKeep (by decide),h2⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.sweep.batch
  · exact h.sweep.selected
  · exact h.index

end Quic.OnAck.RISCV64
