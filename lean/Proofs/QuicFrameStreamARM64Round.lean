import Proofs.QuicFrameStreamSelectors
import Proofs.QuicFrameStreamARM64Advance

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

def roundLog (os : OS) (p : Buffers) (stop n : Nat) (present : Bool)
    (rest : Nat → List Nat → List Event) (i : Nat) (ts : List Nat) :=
  fieldLog p stop i (ts.headD 0) present ++
    if cut present ts i stop then [] else
      saveLog os p n ++ advanceLog p ++ rest (nextPos present ts i) (nextTags present ts)

abbrev picks (a : Invocation os) (i n : Nat) :=
  tags (cpuRead (original a)) a.b.packet a.input.q.stop i n

variable {xs : List Address} {k : Address} {i j : Nat} {present : Bool}

theorem fieldLog_eq (a : Invocation os) (i : Nat) (n : Nat) (present : Bool) :
    fieldLog a.b a.input.q.stop i ((picks a i (n + enabled present)).headD 0) present =
      fieldLog a.b a.input.q.stop i (widthAt a i) present := by
  cases present
  · simp [fieldLog]
  by_cases hi : a.input.q.stop ≤ i
  · simp [fieldLog,hi]
  simp only [picks,enabled,if_true,tags_head n (Nat.lt_of_not_ge hi) a.input.cap,List.headD_cons]

theorem shortRound (e : Loaded load a) (q : Reading a xs k i s)
    (pc : At a s 56) (start : i ≤ a.input.q.stop)
    (mask : present = decide (BitVec.ofNat 64 a.input.q.kind &&& k ≠ 0#64))
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i present none)
    (rest : Nat → List Nat → List Event) (n : Nat) :
    ∃ t, Runs a (roundLog os a.b a.input.q.stop xs.length present rest i
      (picks a i (n + enabled present))) s t ∧ Epilogue a (original a) t ∧ At a t 236 := by
  obtain ⟨t,r,out⟩ := readField e q pc start mask sc
  refine ⟨t,?_,out⟩
  rw [roundLog,fieldLog_eq,if_pos (tags_cut sc n a.input.cap),List.append_nil]
  exact r

theorem goodRound (e : Loaded load a) {v : Varint} (q : Reading a xs k i s)
    (pc : At a s 56) (start : i ≤ a.input.q.stop)
    (mask : present = decide (BitVec.ofNat 64 a.input.q.kind &&& k ≠ 0#64))
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i present (some (v,j)))
    (choice : k = 8#64 ∨ k = 4#64 ∨ k = 2#64) (small : xs.length < 6) (n : Nat) :
    ∃ u, Reading a (xs ++ [BitVec.ofNat 64 v.val]) (k >>> (1 : Nat)) j u ∧
      At a u (if k ≠ 2#64 then 56 else 160) ∧
      ∀ (rest : Nat → List Nat → List Event) t, Runs a (rest j (picks a j n)) u t →
        Runs a (roundLog os a.b a.input.q.stop xs.length present rest i
          (picks a i (n + enabled present))) s t := by
  obtain ⟨x,r,out⟩ := readField e q pc start mask sc
  change Produced a xs k j (BitVec.ofNat 64 v.val) x ∧ _ at out
  obtain ⟨y,r',qy,py⟩ := saveField e out.1 out.2 small
  obtain ⟨u,r'',qu,pu⟩ := advanceField e qy py choice
  refine ⟨u,qu,pu,?_⟩
  intro rest t more
  obtain ⟨ok,pos,tail⟩ := tags_next sc n start a.input.cap
  rw [roundLog,fieldLog_eq,if_neg ok,pos,tail]
  exact r.append ((r'.append r'').append more)

end Quic.FrameStream.ARM64
