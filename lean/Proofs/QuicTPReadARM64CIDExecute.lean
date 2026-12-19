import Proofs.QuicTPReadARM64CIDBack

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



def cidTrace {os : OS} (a : Invocation os) (k : Identity) (s : Arm64.State) : CIDTrace :=
  (Quic.CidIs.ARM64.publicTrace (cidCall a k).actualEntry
    (Quic.CidIs.ARM64.destination (os := cidOS os) (cidCall a k)) s).map Quic.CidIs.ARM64.liftEvent

theorem CIDArrived.paired {d : Invocation os} {load : Load os.profile} {w y : Wire}
    {q' : Pending} {cur' last' : Address}
    (h : CIDArrived a s k cur last wire v q) (other : CIDArrived d t k cur' last' y w q')
    (e : Loaded l a) (f : Loaded load d) (layout : a.b = d.b)
    (allowed : k.allowed (peerContext a) = true) (allowed' : k.allowed (peerContext d) = true)
    (small : v.length ≤ 20) (len : v.length = w.length)
    (same : (k.expected (peerContext a)).length = (k.expected (peerContext d)).length) :
    cidTrace a k s = cidTrace d k t := by
  have key := h.keyEq e allowed small
  rw [layout,len,same,← other.keyEq f allowed' (len ▸ small)] at key
  exact congrArg (List.map Quic.CidIs.ARM64.liftEvent) (Quic.CidIs.ARM64.callerTrace key)

theorem CIDArrived.execute (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a) (rest : Children Arm64.State)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (cidChildren a rest))
        [.nested .cid (.inr (.inl (cidTrace a k s)))] s t ∧
      (cidTrace a k s).length ≤ 10 * v.length + 21 ∧
      CIDBack a t (cidOffset k+4) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  have entry := h.certify e z allowed small
  have ret := (cidBinding e k).2.2.2
  have count := (h.operands e allowed small).1
  obtain ⟨t,obs,live,status,mem,frame,len,calls⟩ :=
    Quic.CidIs.ARM64.callerFacts (cidOS os) (cidCall a k) s entry
  have observed := obs
  obtain ⟨_,_,_,pc,_⟩ := obs
  have back := h.back e allowed small (pc.trans ret) live frame mem
  have mapped : (cidTrace a k s).length ≤ 7 * (Quic.CidIs.ARM64.count s).toNat + 21 := by
    rw [cidTrace,List.length_map];exact len
  have run : cidReturn a s t := (h.iff_observed e).mpr ⟨_,observed⟩
  have unique : ∀ u, cidReturn a s u → t = u := by
    intro u done
    obtain ⟨_,other⟩ := (h.iff_observed e).mp done
    exact Quic.CidIs.ARM64.callerUnique observed other
  have witness : cidWitness a s t (cidTrace a k s) :=
    ⟨cidSite os k,cidKind os k,entry,observed,calls,mem,status,mapped⟩
  refine ⟨t,.call .cid (cidPresent os) (congrArg some h.pc) run witness unique,?_,back⟩
  rw [count] at mapped
  omega

end Quic.TPRead.ARM64
