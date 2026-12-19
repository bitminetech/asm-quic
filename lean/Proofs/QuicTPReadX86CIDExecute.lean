import Proofs.QuicTPReadX86CIDBack

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



def cidTrace {os : OS} (a : Invocation os) (k : Identity) (s : Cpu) : CIDTrace :=
  (Quic.CidIs.X86_64.publicTrace (cidCall a k).actualEntry
    (Quic.CidIs.X86_64.destination (os := cidOS os) (cidCall a k)) s)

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
  exact Quic.CidIs.X86_64.callerTrace key

theorem CIDArrived.execute (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a) (rest : Children Cpu)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    ∃ t, Route engine os.profile a.b (decodedChildren a (cidChildren a rest))
        [.nested .cid (.inr (.inl (cidTrace a k s)))] s t ∧
      (cidTrace a k s).length ≤ 10 * v.length + 21 ∧
      CIDBack a t (cidOffset k+5) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  have entry := h.certify e z allowed small
  have ret := (cidBinding e k).2.2.2
  have count := (h.operands e allowed small).1
  obtain ⟨t,obs,live,status,sp,mem,ambient,len,calls⟩ :=
    Quic.CidIs.X86_64.callerFacts (cidOS os) (cidCall a k) s entry
  have observed := obs
  have back := h.back e allowed small (obs.2.1.trans ret) live sp (cidDirection obs.1) ambient mem
  have run : cidReturn a s t := (h.iff_observed e).mpr ⟨_,observed⟩
  have unique : ∀ u, cidReturn a s u → t = u := by
    intro u done
    obtain ⟨_,other⟩ := (h.iff_observed e).mp done
    exact Quic.CidIs.X86_64.callerUnique entry observed other
  have witness : cidWitness a s t (cidTrace a k s) :=
    ⟨cidSite os k,cidKind os k,entry,observed,calls,mem,status,len⟩
  refine ⟨t,.call .cid (cidPresent os) (congrArg some h.pc) run witness unique,?_,back⟩
  rw [count] at len
  exact len

end Quic.TPRead.X86_64
