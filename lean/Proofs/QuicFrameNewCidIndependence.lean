import Expected.QuicFrameNewCidMachine
import Proofs.QuicFrameNewCidLists

namespace Quic.FrameNewCid.Registered

open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamDropRx (readLE_bound readLE_succ readLE_agree)
open Quic.Put24.Contract (Profile)
open EthLib.Base.ByteOrder (toLE)

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
variable {b : Buffers} {p : Profile} {m orig : Bytes}


variable {s t : Bytes} {n a : Nat}

theorem Agree.read (h : Agree s t n) (b : Nat) (hi : b+8 ≤ n) :
    readLE s b 8 = readLE t b 8 :=
  readLE_agree fun i lim => h _ (by omega)

theorem Agree.put (h : Agree s t n) (b v : Nat) : Agree (putWord s b v) (putWord t b v) n := by
  intro i hi
  simp only [putWord,Write.apply,h i hi]

theorem Agree.putList (h : Agree s t n) (b : Nat) (xs : List UInt8) :
    Agree (place s b xs) (place t b xs) n := by
  intro i hi
  simp only [place,h i hi]

theorem Agree.active (h : Agree s t n) (bound : a+2520 ≤ n) :
    Agree (activate s a) (activate t a) n := by
  unfold activate flags
  rw [h.read (a+72) (by omega)]
  exact h.put _ _

theorem Agree.snapshot (h : Agree s t n) (bound : a+2520 ≤ n) :
    controls s a = controls t a := by
  unfold controls current spare floorOffset pending
  rw [h.read (a+104) (by omega),h.read (a+104+32) (by omega),h.read (a+160+32) (by omega),
    h.read (a+216) (by omega),h.read (a+224) (by omega)]

theorem Agree.change (h : Agree s t n) (bound : a+2520 ≤ n) (k : Header) (f q : Nat) (x : Action) :
    Agree (commit s a k f q x) (commit t a k f q x) n := by
  have seg : (fun i : Fin 56 => s (a+spare+i.val)) = (fun i : Fin 56 => t (a+spare+i.val)) := by
    funext i
    exact h _ (by unfold spare;omega)
  have saved := (h.put (a+floorOffset) f).put (a+pending) q
  simp only [commit,seg]
  cases x with
  | keep => exact saved
  | installCurrent => exact (saved.putList _ _).active bound
  | installSpare => exact saved.putList _ _
  | promote => exact ((saved.putList _ _).active bound).put _ _
  | promoteAndFill => exact ((saved.putList _ _).active bound).putList _ _
  | clearSpare => exact saved.put _ _

def Congruent (x y : Result) (n : Nat) :=
  x.status = y.status ∧ x.error = y.error ∧ x.next = y.next ∧ Agree x.arena y.arena n

theorem Agree.result (h : Agree s t n) (bound : a+2520 ≤ n) (k : Header) :
    Congruent (applyFrame s a k) (applyFrame t a k) n := by
  unfold applyFrame
  rw [h.snapshot bound]
  cases decideFrame (controls t a) k.seq k.prior with
  | reject => exact ⟨rfl,rfl,rfl,h⟩
  | accept => exact ⟨rfl,rfl,rfl,h.change bound k _ _ _⟩

theorem SameInput.result {d : Buffers} {x y : Bytes} (h : SameInput b d x y)
    (g : Geometry p b) : Congruent (expected b x) (expected d y) b.extent := by
  obtain ⟨args,_,eq,states⟩ := h
  unfold expected reference
  rw [← eq,← args]
  cases parse b.args.stop (wire b.args (view x b.packet)) with
  | none => exact ⟨rfl,rfl,rfl,states⟩
  | some k => exact states.result g.slot k

theorem reports_agree {d : Buffers} {x y u v : Bytes} {c z : Quic.Baseline.Address}
    (g : Geometry p b) (h : SameInput b d x y) (l : reported b x u c) (r : reported d y v z) :
    c = z ∧ Agree (view u b.state) (view v d.state) b.extent ∧
    (c = 0 → answer b u = answer d v) := by
  obtain ⟨st,err,next,state⟩ := h.result g
  obtain ⟨lc,_,ls,lo,_⟩ := l
  obtain ⟨rc,_,rs,ro,_⟩ := r
  have eq := lc.trans ((congrArg (BitVec.ofNat 64) st).trans rc.symm)
  refine ⟨eq,fun i hi => (ls i hi).trans ((state i hi).trans (rs i (h.2.1 ▸ hi)).symm),?_⟩
  intro zero
  rw [lo zero,ro (eq.symm.trans zero),err,next]

end Quic.FrameNewCid.Registered
