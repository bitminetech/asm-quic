import Proofs.QuicOnStopSendingIndependence
import Proofs.QuicOnStreamFrameRetain
import Expected.QuicOnStreamFrameMachine

namespace Quic.OnStreamFrame.Registered

open Quic.HeapAlloc
open Quic.PeerStream.Registered (Agree SameOutcome)
open Quic.OnStopSending (pendingUnique)

set_option maxHeartbeats 2000000
variable {x y : Bytes}

theorem boundedSame {n k : Nat} (eq : n = k) (h : Agree n x y) :
    bounded n x = bounded k y := by
  subst k
  funext i
  unfold bounded
  split
  · exact h i (by assumption)
  · rfl

theorem sameResult {b c : Buffers} (r : Resources b x) (s : Resources c y)
    (o : Owned r) (j : Owned s) (eq : SameInput b c x y) :
    (expected o).offset = (expected j).offset ∧ (expected o).error = (expected j).error ∧
      Agree b.extent (expected o).arena (expected j).arena := by
  have ext := eq.extent
  have arena : Agree b.extent (view x b.state) (view y c.state) := eq.state
  have req : Agree 48 (view x b.request) (view y c.request) := eq.request
  have read (n : Nat) (bound : n+8 ≤ 48) :
      readLE x (b.request.toNat+n) 8 = readLE y (c.request.toNat+n) 8 := by
    apply StreamDropRx.readLE_agree
    intro i hi
    simpa only [view,Nat.add_assoc] using req (n+i) (by omega)
  have size : r.size = s.size := by
    have a := r.offset.symm.trans ((read 16 (by decide)).trans s.offset)
    have d := r.count.symm.trans ((read 24 (by decide)).trans s.count)
    have f := r.skip.symm.trans ((read 32 (by decide)).trans s.skip)
    have g := r.final.symm.trans ((read 40 (by decide)).trans s.final)
    cases l : r.size; cases h : s.size; rw [l,h] at a d f g; congr
  have owner : conn r = conn s := by
    rw [conn,conn,← r.peer.owner,← s.peer.owner]
    exact read 0 (by decide)
  unfold expected reference
  by_cases small : r.size.stop < StreamRead.streamLimit
  case neg =>
    rw [if_neg small,← size,if_neg small]
    exact ⟨rfl,rfl,arena⟩
  rw [if_pos small,if_pos (by rw [← size]; exact small)]
  let one := receive b.extent b.dataSize (resolved r) (conn r) r.size o.rx (view x b.data)
  let two := receive c.extent c.dataSize (resolved s) (conn s) s.size j.rx (view y c.data)
  change one.offset = two.offset ∧ one.error = two.error ∧ Agree b.extent one.arena two.arena
  unfold one two
  have same : SameOutcome b.extent (resolved r) (resolved s) :=
    PeerStream.Registered.sameReference r.peer s.peer ext arena (fun i hi => req i (by omega))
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
  have err : transport (resolved r) (conn r) r.size = transport (resolved s) (conn s) s.size := by
    unfold transport
    by_cases c : checkSize (resolved r)
    · rw [if_pos c,if_pos (check.mp c),test c]
    · rw [if_neg c,if_neg (mt check.mpr c),same.error]
  have ok : accepted (resolved r) (conn r) r.size ↔ accepted (resolved s) (conn s) s.size :=
    ⟨fun h => ⟨check.mp h.1,by rw [← test h.1]; exact h.2⟩,
     fun h => ⟨check.mpr h.1,by rw [test (check.mpr h.1)]; exact h.2⟩⟩
  unfold receive
  by_cases yes : accepted (resolved r) (conn r) r.size
  case neg =>
    simp only [if_neg yes,if_neg (mt ok.mpr yes)]
    exact ⟨same.offset,err,same.arena⟩
  simp only [if_pos yes,if_pos (ok.mp yes)]
  have z := yes.1.1
  have fit := (selected_bounds r z).1
  have charged : Agree b.extent (credited (resolved r) (conn r) r.size)
      (credited (resolved s) (conn s) s.size) := by
    unfold credited
    rw [← test yes.1,← same.offset,← owner,← size]
    dsimp only
    split
    · exact ((same.arena.write _).write _).write _
    · exact (same.arena.write _).write _
  have clip : clipped (credited (resolved r) (conn r) r.size) (resolved r).offset r.size =
      clipped (credited (resolved s) (conn s) s.size) (resolved s).offset s.size := by
    unfold clipped
    rw [← same.offset,charged.read (k := (resolved r).offset+312) (w := 8) (by omega),size]
  have chains : o.rx = j.rx := by
    obtain ⟨k,_,_,grant,_⟩ := o.resolve z
    obtain ⟨l,ident,slot,other,more⟩ := j.resolve (by rw [← same.offset]; exact z)
    clear ident slot more
    revert l
    rw [← ext,← same.offset]
    intro l other
    exact pendingUnique fit same.arena grant other
  have data := boundedSame eq.dataSize eq.data
  have state := boundedSame ext charged
  rw [clip]
  split
  · rw [chains,state,data,same.offset]
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  · exact ⟨same.offset,rfl,charged⟩

end Quic.OnStreamFrame.Registered
