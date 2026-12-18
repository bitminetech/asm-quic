import Proofs.QuicOnStopSendingIndependence
import Proofs.QuicOnResetStreamQueues

namespace Quic.OnResetStream.Registered

open Quic.HeapAlloc
open Quic.PeerStream.Registered (Agree SameOutcome)
open Quic.OnStopSending (pendingUnique rxAgree)

set_option maxHeartbeats 2000000
variable {x y : Bytes}

theorem sameResult {b c : Buffers} {u v : Bytes} (r : Resources b x) (s : Resources c y)
    (o : Owned r) (j : Owned s) (ext : b.extent = c.extent)
    (arena : Agree b.extent (view x b.state) (view y c.state))
    (req : Agree 40 (view x b.request) (view y c.request))
    (left : Outcome r o u) (right : Outcome s j v) :
    SameOutcome b.extent (resolved r) (resolved s) ∧
      transport (resolved r) (conn r) r.size = transport (resolved s) (conn s) s.size ∧ Agree b.extent u v := by
  have same : SameOutcome b.extent (resolved r) (resolved s) :=
    PeerStream.Registered.sameReference r.peer s.peer ext arena (fun i hi => req i (by omega))
  have code : r.errorCode.val = s.errorCode.val := by
    rw [← r.value,← s.value]
    apply StreamDropRx.readLE_agree
    intro i hi
    simpa only [view,Nat.add_assoc] using req (16+i) (by omega)
  have owner : conn r = conn s := by
    rw [conn,conn,← r.peer.owner,← s.peer.owner]
    apply StreamDropRx.readLE_agree
    intro i hi
    exact req i (by omega)
  have size : r.size = s.size := by
    have value : r.size.val = s.size.val := by
      rw [← r.finalSize,← s.finalSize]
      apply StreamDropRx.readLE_agree
      intro i hi
      simpa only [view,Nat.add_assoc] using req (24+i) (by omega)
    cases a : r.size; cases b : s.size; rw [a,b] at value; congr
  obtain ⟨one,p,h₁⟩ := left.reference
  obtain ⟨two,q,h₂⟩ := right.reference
  rw [← ext] at h₂ q
  have check : checkSize (resolved r) ↔ checkSize (resolved s) := by
    unfold checkSize
    rw [← same.offset]
    by_cases z : (resolved r).offset = 0
    · simp [z]
    have fit := (selected_bounds r z).1
    unfold StreamDrop.receiveDone
    rw [same.arena.read (k := StreamDrop.flagsField (resolved r).offset) (w := 8)
      (by unfold StreamDrop.flagsField; omega)]
  have test : checkSize (resolved r) →
      limits (resolved r) (conn r) r.size = limits (resolved s) (conn s) s.size := by
    intro active
    have fit := (selected_bounds r active.1).1
    have sep := (connectionBounds r active.1).1
    unfold limits credit
    rw [← owner,← size,← same.offset]
    dsimp only
    rw [same.arena.read (k := (resolved r).offset + RxLimits.streamSeenOffset) (w := 8)
          (by unfold RxLimits.streamSeenOffset; omega),
        same.arena.read (k := (resolved r).offset + RxLimits.streamFinalOffset) (w := 8)
          (by unfold RxLimits.streamFinalOffset; omega),
        same.arena.read (k := (resolved r).offset + RxLimits.streamMaxOffset) (w := 8)
          (by unfold RxLimits.streamMaxOffset; omega),
        same.arena.read (k := conn r + RxLimits.connectionSeenOffset) (w := 8)
          (by unfold RxLimits.connectionSeenOffset; omega),
        same.arena.read (k := conn r + RxLimits.connectionMaxOffset) (w := 8)
          (by unfold RxLimits.connectionMaxOffset; omega)]
  refine ⟨same,?_,Agree.trans h₁ (Agree.trans ?_ fun i hi => (h₂ i hi).symm)⟩
  · unfold transport
    by_cases c : checkSize (resolved r)
    · rw [if_pos c,if_pos (check.mp c),test c]
    · rw [if_neg c,if_neg (mt check.mpr c),same.error]
  have ok : accepted (resolved r) (conn r) r.size ↔ accepted (resolved s) (conn s) s.size :=
    ⟨fun h => ⟨check.mp h.1,by rw [← test h.1]; exact h.2⟩,
     fun h => ⟨check.mpr h.1,by rw [test (check.mpr h.1)]; exact h.2⟩⟩
  unfold Result at p q
  by_cases yes : accepted (resolved r) (conn r) r.size
  · rw [if_pos yes] at p
    rw [if_pos (ok.mp yes)] at q
    have z := yes.1.1
    have fit := (selected_bounds r z).1
    have sep := (connectionBounds r z).1
    have charged : Agree b.extent (credited (resolved r) (conn r) r.size)
        (credited (resolved s) (conn s) s.size) := by
      unfold credited
      rw [← test yes.1,← same.offset,← owner]
      exact ((same.arena.write _).write _).write _
    have updated : Agree b.extent (update (resolved r) (conn r) r.errorCode r.size)
        (update (resolved s) (conn s) s.errorCode s.size) := by
      unfold update done
      dsimp only
      rw [charged.read (k := conn r+2144) (w := 8) (by omega),
          charged.read (k := (resolved r).offset+312) (w := 8) (by omega),
          charged.read (k := StreamDrop.flagsField (resolved r).offset) (w := 8)
            (by unfold StreamDrop.flagsField; omega),code,owner,size,same.offset]
      rw [owner,size] at charged
      exact (((charged.write _).write _).write _).write _
    have chains : o.rx = j.rx := by
      obtain ⟨k,_,_,grant⟩ := changeQueues o z
      obtain ⟨l,ident,slot,other⟩ := changeQueues j (by rw [← same.offset]; exact z)
      clear ident slot
      revert l
      rw [← ext,← same.offset]
      intro l other
      exact pendingUnique fit updated grant other
    obtain ⟨_,a⟩ := p
    obtain ⟨_,d⟩ := q
    rw [← chains,← same.offset] at d
    exact rxAgree updated a d
  · rw [if_neg yes] at p
    rw [if_neg (mt ok.mpr yes)] at q
    rw [p,q]
    exact same.arena

end Quic.OnResetStream.Registered
