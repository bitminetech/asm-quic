import Proofs.QuicStateSizeARM64Restore

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)

variable {os : OS} {l : Load os.profile} {a : Invocation os}
open Quic.Layout.ARM64 (readWord_at)

open Quic.Layout (Result Outcome status)

def cfg (s : State) := byteAt s (configPtr s)
def initial (s : State) := saveWords s 12
def temporary (s : State) : Region := ⟨work s,48⟩

def laidOut (s : State) : Outcome → Memory
  | .layout r =>
    let ptr := work s+16
    let m := (extents s).write64 (ptr + 0) (BitVec.ofNat 64 r.stateSize)
    let m := m.write64 (ptr + 8) (BitVec.ofNat 64 r.connectionOffset)
    let m := m.write64 (ptr + 16) (BitVec.ofNat 64 r.streamOffset)
    m.write64 (ptr + 24) (BitVec.ofNat 64 r.heapOffset)
  | _ => extents s

theorem matched {os : OS} {ld : Load os.profile} {x t s : State} {z : Outcome}
    (admitted : Quic.Layout.ARM64.Entry os ld x)
    (run : ∃ tr, Quic.Layout.ARM64.Fetched (Quic.Layout.ARM64.program ld.actualEntry) x tr t)
    (ref : (Quic.Layout.ARM64.registered os).reference ld x = z)
    (memory : x.mem = extents s) (ptr : outputPtr x = work s + 16) :
    t.mem = laidOut s z := by
  obtain ⟨tr,done,r,_,_,mem⟩ := Quic.Layout.ARM64.replayReference os ld x admitted
  obtain ⟨other,exec⟩ := run
  obtain ⟨_,same⟩ := Quic.Layout.ARM64.fetched_deterministic r exec
  rw [same,ref] at mem
  refine mem.trans ?_
  cases z with
  | invalid | small => exact memory
  | layout r =>
    change (((x.mem.write64 (outputPtr x + 0) (BitVec.ofNat 64 r.stateSize)).write64
      (outputPtr x + 8) (BitVec.ofNat 64 r.connectionOffset)).write64
      (outputPtr x + 16) (BitVec.ofNat 64 r.streamOffset)).write64
      (outputPtr x + 24) (BitVec.ofNat 64 r.heapOffset) = _
    rw [ptr,memory]; rfl

theorem returnedMem (e : Entry os l a) {t : State}
    (out : Returned (registered os) l a (child l.actualEntry a.cpu) t) :
    t.mem = laidOut a.cpu (reference (cfg a.cpu)) := by
  have h := ready e
  exact matched (os := os) (ld := a.child) (x := child l.actualEntry a.cpu)
    h.admitted out.execution h.agrees rfl rfl

theorem tempFrame {s b os} (e : Start os b s) (out : Outcome) :
    MemoryFrame (temporary s).Contains (saveWords s 12) (laidOut s out) := by
  have valid : (temporary s).Valid :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 48 ≤ 144) (work s).toNat) e.valid
  have touch (d : Nat) (h : d+8 ≤ 48) (i : Nat) (hi : i < 8) :
      (temporary s).Contains (work s + BitVec.ofNat 64 d + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact inside valid (by change d + i < 48; omega)
  have seed : MemoryFrame (temporary s).Contains (saveWords s 12) (extents s) :=
    (MemoryFrame.word _ _ _ (by simpa using touch 0 (by decide))).trans (.word _ _ _ (touch 8 (by decide)))
  cases out with
  | small | invalid => exact seed
  | layout r =>
    unfold laidOut
    simp only [BitVec.add_assoc]
    exact (((seed.trans (.word _ _ _ (touch 16 (by decide)))).trans
      (.word _ _ _ (touch 24 (by decide)))).trans (.word _ _ _ (touch 32 (by decide)))).trans
      (.word _ _ _ (touch 40 (by decide)))

theorem preserved {s b os} (e : Start os b s) (out : Outcome) : Storage s (laidOut s out) 12 := by
  have saved := stored e 12 (by decide)
  have tmp := tempFrame e out
  refine ⟨saved.safe.trans (tmp.weaken ?_),?_⟩
  · intro v hv
    exact ⟨hv.1,Nat.lt_of_lt_of_le hv.2 (Nat.add_le_add_left (by decide : 48 ≤ 144) _)⟩
  · intro i hi
    refine (tmp.read64 _ ?_).trans (saved.restore i hi)
    intro j hj hit
    have nat : (slot s i + BitVec.ofNat 64 j).toNat = (work s).toNat + (48+8*i+j) := by
      rw [slot,save_eq,BitVec.add_assoc (work s) 48,show (48 : Address) = BitVec.ofNat 64 48 from rfl,
        ← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
      exact offset_nat e.valid (d := 48+8*i+j) (w := 1) (by change 48+8*i+j+1 ≤ 144; omega) (by decide)
    have bad : (slot s i + BitVec.ofNat 64 j).toNat < (work s).toNat + 48 := hit.2
    omega

theorem firstWord (s : State) (r : Result) :
    (laidOut s (.layout r)).read64 (work s+16) = BitVec.ofNat 64 r.stateSize := by
  have apart (x : Address) (d : Nat) (lo : 8 ≤ d) (hi : d ≤ 24) :
      Quic.PTOPeriodUncapped.apart x 8 (x+BitVec.ofNat 64 d) 8 := by
    intro i hi' j hj eq
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    have both := congrArg (· - x) eq
    simp only [BitVec.add_comm x,BitVec.add_sub_cancel] at both
    have same := congrArg BitVec.toNat both
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at same
    omega
  let p := work s + 16
  let m := (extents s).write64 (p + 0) (BitVec.ofNat 64 r.stateSize)
  let n := m.write64 (p + 8) (BitVec.ofNat 64 r.connectionOffset)
  let q := n.write64 (p + 16) (BitVec.ofNat 64 r.streamOffset)
  refine (write64_readOutside q (p+24) p (BitVec.ofNat 64 r.heapOffset)
    (apart p 24 (by decide) (by decide))).trans ?_
  refine (write64_readOutside n (p+16) p (BitVec.ofNat 64 r.streamOffset)
    (apart p 16 (by decide) (by decide))).trans ?_
  refine (write64_readOutside m (p+8) p (BitVec.ofNat 64 r.connectionOffset)
    (apart p 8 (by decide) (by decide))).trans ?_
  have zero : p + 0 = p := by simp
  unfold m
  rw [zero]
  exact word_roundtrip _ _ _

end Quic.StateSize.ARM64
