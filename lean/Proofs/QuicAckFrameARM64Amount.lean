import Proofs.QuicAckFrameARM64Time

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}
def amountLog (b : Buffers) : List Event :=
  [⟨b.entry + 292,4,[]⟩]

theorem amountStep (e : Loaded l a) (h : Inputs a.b (original a) x)
    (p73 : At a s 292) (q : Accum a x 0 (selected x).length bs s) :
    ∃ t, Runs a (amountLog a.b) s t ∧ Ready a 2 (countField h.valid) (x.start+bs.length) t ∧
      Accum a x 0 (selected x).length bs t := by
  let u74 := opaa1703e1 s
  have r73 := site73 e p73
  have p74 : At a u74 296 := by
    refine ⟨?_,p73.live,p73.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p73.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  refine ⟨u74,r73,⟨p74,?_,q.next⟩,q.same rfl rfl rfl rfl (by
    intro j hi
    change (s.regs.write 1 _).read j = _
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 1 by bv_omega)])⟩
  rw [countNumber];exact q.cursor.left

theorem amountScope (e : Loaded l a) : Scoped os.profile a.b (amountLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold amountLog
  refine Scoped.cons (g.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

noncomputable def amountFieldLog (p : Profile) (b : Buffers) {x : Input} (hv : Valid x) (off : Nat) :
    List (Observation CallLog) :=
  (amountLog b).map Observation.step ++ emitLog p b 2 (countField hv) off

theorem amountField (e : Loaded l a) (z : Environment a) (h : Inputs a.b (original a) x)
    (p : At a s 292) (q : Accum a x 0 (selected x).length bs s)
    (fit : x.start + (bs ++ Varint.encodeList (countField h.valid)).length ≤ 1184) :
    ∃ t, Route engine os.profile a.b (children a) (amountFieldLog os.profile a.b h.valid (x.start+bs.length)) s t ∧
      At a t 368 ∧ Accum a x 0 (selected x).length (bs ++ Varint.encodeList (countField h.valid)) t := by
  obtain ⟨u,r,b,c⟩ := amountStep e h p q
  obtain ⟨t,d,pos,acc,_⟩ := advance e z c.cursor c.pkt b fit
  exact ⟨t,Route.append (Route.block r (amountScope e)) d,pos,acc⟩

end Quic.AckFrame.ARM64
