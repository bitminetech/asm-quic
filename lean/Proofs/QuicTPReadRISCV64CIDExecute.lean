import Proofs.QuicTPReadRISCV64CIDBack

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


def cidTrace (a : Invocation) (k : Identity) (s : RAMMachine) : CIDTrace :=
  Quic.CidIs.RISCV64.publicTrace (Quic.CidIs.RISCV64.nativeKey (cidCall a k) (cidGuest a s)) (mapping a s)

theorem CIDArrived.paired {d : Invocation} {load : Load .linuxRV} {w y : Wire}
    {q' : Pending} {cur' last' : Address}
    (h : CIDArrived a s k cur last wire v q) (other : CIDArrived d t k cur' last' y w q')
    (e : Loaded l a) (f : Loaded load d) (layout : a.b = d.b)
    (allowed : k.allowed (peerContext a) = true) (allowed' : k.allowed (peerContext d) = true)
    (small : v.length ≤ 20) (len : v.length = w.length)
    (same : (k.expected (peerContext a)).length = (k.expected (peerContext d)).length) :
    cidTrace a k s = cidTrace d k t := by
  have key := h.keyEq e allowed small
  rw [layout,len,same,← other.keyEq f allowed' (len ▸ small)] at key
  exact Quic.CidIs.RISCV64.callerTrace key

theorem CIDArrived.execute (h : CIDArrived a s k cur last wire v q)
    (e : Loaded l a) (z : CIDGrant a) (rest : Children RAMMachine)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (cidChildren a rest))
        [.nested .cid (.inr (.inl (cidTrace a k s)))] s t ∧
      (cidTrace a k s).length ≤ 10 * v.length + 21 ∧
      CIDBack l a t (cidOffset k+4) cur last wire q (matchesID (k.expected (peerContext a)) v) := by
  have entry := h.certify e z allowed small
  have ret := (cidBinding e k).2.2.2
  have count := (h.operands e allowed small).1
  obtain ⟨out,obs,status,ctrl,aux,mem,len,calls⟩ :=
    Quic.CidIs.RISCV64.callerFacts (cidCall a k) (cidGuest a s) entry
  let t := out.cpu
  have observed : Quic.CidIs.RISCV64.observes (cidCall a k) (cidGuest a s) (cidTrace a k s)
      {cidGuest a s with cpu := t} := ⟨obs.1,obs.2.1,⟨rfl,rfl,rfl⟩,obs.2.2.2⟩
  have back := h.back (t := t) e allowed small (obs.2.1.trans (congrArg some ret)) ctrl mem
  have total : (Quic.CidIs.RISCV64.key (cidCall a k) (cidGuest a s)).count = v.length := by
    rw [h.keyEq e allowed small];rfl
  have run : cidReturn a s t := (h.iff_observed e).mpr ⟨_,observed⟩
  have unique : ∀ u, cidReturn a s u → t = u := by
    intro u done
    obtain ⟨_,other⟩ := (h.iff_observed e).mp done
    exact Quic.CidIs.RISCV64.callerUnique observed other
  have witness : cidWitness a s t (cidTrace a k s) :=
    ⟨cidSite k,cidKind k,entry,observed,calls,mem,status,len⟩
  refine ⟨t,.call .cid cidPresent h.pc run witness unique,?_,back⟩
  rw [total] at len
  exact Nat.le_trans len (by omega)

end Quic.TPRead.RISCV64
