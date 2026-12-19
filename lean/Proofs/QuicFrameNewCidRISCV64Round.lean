import Proofs.QuicFrameStreamSelectors
import Proofs.QuicFrameNewCidRISCV64Advance

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.FrameStream (Scan)
open Quic.FrameStream.Registered (tags nextPos nextTags cut tags_next tags_cut tags_head enabled)
open EthLib.Networking.Quic (Varint)

def roundLog (p : Buffers) (stop n : Nat)
    (rest : Nat → List Nat → List Event) (i : Nat) (ts : List Nat) :=
  fieldLog p stop i (ts.headD 0) ++
    if cut true ts i stop then [] else
      saveLog p n ++ advanceLog p ++ rest (nextPos true ts i) (nextTags true ts)

abbrev picks (a : Invocation) (i n : Nat) :=
  tags (cpuRead (original a)) a.b.packet a.input.q.stop i n

variable {xs : List Address} {k : Address} {i j : Nat}

theorem fieldLog_eq (e : Loaded load a) (i : Nat) (n : Nat) :
    fieldLog a.b a.input.q.stop i ((picks a i (n + enabled true)).headD 0) =
      fieldLog a.b a.input.q.stop i (widthAt a i) := by
  by_cases hi : a.input.q.stop ≤ i
  · simp [fieldLog,hi]
  simp only [picks,enabled,if_true,tags_head n (Nat.lt_of_not_ge hi) e.cap,List.headD_cons]

theorem shortRound (e : Loaded load a) (q : Reading a xs k i s)
    (pc : At (a := a) load s 46) (start : i ≤ a.input.q.stop)
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i true none)
    (rest : Nat → List Nat → List Event) (n : Nat) :
    ∃ t, Runs a (roundLog a.b a.input.q.stop xs.length rest i
      (picks a i (n + enabled true))) s t ∧ Epilogue a (original a) t ∧ At (a := a) load t 470 := by
  obtain ⟨t,r,out⟩ := readField e q pc start sc
  refine ⟨t,?_,out⟩
  rw [roundLog,fieldLog_eq e,if_pos (tags_cut sc n e.cap),List.append_nil]
  exact r

theorem goodRound (e : Loaded load a) {v : Varint} (q : Reading a xs k i s)
    (pc : At (a := a) load s 46) (start : i ≤ a.input.q.stop)
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i true (some (v,j)))
    (choice : k = 16#64 ∨ k = 8#64) (small : xs.length < 6) (n : Nat) :
    ∃ u, Produced a (xs ++ [BitVec.ofNat 64 v.val]) (k >>> (1 : Nat)) j (BitVec.ofNat 64 v.val) u ∧
      At (a := a) load u (if k ≠ 8#64 then 46 else 120) ∧
      ∀ (rest : Nat → List Nat → List Event) t, Runs a (rest j (picks a j n)) u t →
        Runs a (roundLog a.b a.input.q.stop xs.length rest i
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

end Quic.FrameNewCid.RISCV64
