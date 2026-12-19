import Proofs.QuicFrameStreamSelectors
import Proofs.QuicFrameNewCidARM64Advance

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.FrameStream (Scan)
open Quic.FrameStream.Registered (tags nextPos nextTags cut tags_next tags_cut tags_head enabled)
open EthLib.Networking.Quic (Varint)

def roundLog (os : OS) (p : Buffers) (stop n : Nat)
    (rest : Nat → List Nat → List Event) (i : Nat) (ts : List Nat) :=
  fieldLog p stop i (ts.headD 0) ++
    if cut true ts i stop then [] else
      saveLog os p n ++ advanceLog p ++ rest (nextPos true ts i) (nextTags true ts)

abbrev picks (a : Invocation os) (i n : Nat) :=
  tags (cpuRead (original a)) a.b.packet a.input.q.stop i n

variable {xs : List Address} {k : Address} {i j : Nat}

theorem fieldLog_eq (e : Loaded load a) (i : Nat) (n : Nat) :
    fieldLog a.b a.input.q.stop i ((picks a i (n + enabled true)).headD 0) =
      fieldLog a.b a.input.q.stop i (widthAt a i) := by
  by_cases hi : a.input.q.stop ≤ i
  · simp [fieldLog,hi]
  simp only [picks,enabled,if_true,tags_head n (Nat.lt_of_not_ge hi) e.cap,List.headD_cons]

theorem shortRound (e : Loaded load a) (q : Reading a xs k i s)
    (pc : At a s 56) (start : i ≤ a.input.q.stop)
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i true none)
    (rest : Nat → List Nat → List Event) (n : Nat) :
    ∃ t, Runs a (roundLog os a.b a.input.q.stop xs.length rest i
      (picks a i (n + enabled true))) s t ∧ Epilogue a (original a) t ∧ At a t 596 := by
  obtain ⟨t,r,out⟩ := readField e q pc start sc
  refine ⟨t,?_,out⟩
  rw [roundLog,fieldLog_eq e,if_pos (tags_cut sc n e.cap),List.append_nil]
  exact r

theorem goodRound (e : Loaded load a) {v : Varint} (q : Reading a xs k i s)
    (pc : At a s 56) (start : i ≤ a.input.q.stop)
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i true (some (v,j)))
    (choice : k = 16#64 ∨ k = 8#64) (small : xs.length < 6) (n : Nat) :
    ∃ u, Produced a (xs ++ [BitVec.ofNat 64 v.val]) (k >>> (1 : Nat)) j (BitVec.ofNat 64 v.val) u ∧
      At a u (if k ≠ 8#64 then 56 else 148) ∧
      ∀ (rest : Nat → List Nat → List Event) t, Runs a (rest j (picks a j n)) u t →
        Runs a (roundLog os a.b a.input.q.stop xs.length rest i
          (picks a i (n + enabled true))) s t := by
  obtain ⟨x,r,out⟩ := readField e q pc start sc
  change Produced a xs k j (BitVec.ofNat 64 v.val) x ∧ _ at out
  obtain ⟨y,r',qy,py⟩ := saveField e out.1 out.2 small
  obtain ⟨u,r'',qu,pu⟩ := advanceField e qy py choice
  refine ⟨u,qu,pu,?_⟩
  intro rest t more
  obtain ⟨ok,pos,tail⟩ := tags_next sc n start e.cap
  rw [roundLog,fieldLog_eq e,if_neg ok,pos,tail]
  exact r.append ((r'.append r'').append more)

end Quic.FrameNewCid.ARM64
