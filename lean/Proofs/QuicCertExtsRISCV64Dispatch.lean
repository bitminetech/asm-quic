import Proofs.QuicCertExtsRISCV64Nonhost

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

open EthLib.Networking.Libp2p.Tls (libp2pOid)

def dispatchLog (b : Buffers)  (d : Target) (xs : Key) (critical : Bool) :=
  (hostLog b d xs).map Observation.step ++
    if xs = libp2pOid.data.toList then (relativeLog b ++ memoLog b).map Observation.step
    else nonhostLog b d xs critical

theorem dispatchBound (b : Buffers)  (d : Target) (xs : Key) (critical : Bool) :
    cost (dispatchLog b d xs critical) ≤ 76 := by
  rw [dispatchLog,cost_append,cost_steps]
  rw [show 76 = 16+60 from rfl]
  apply Nat.add_le_add (hostBound b d xs)
  split
  · rw [cost_steps];exact (show 6 ≤ 60 by decide)
  · exact nonhostBound _ _ _ _

theorem dispatch (e : Loaded load a) (c : Posted a s 418 d i start critical)
    {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = d.width)
    (lim : d.width ≤ 2048) (bits : packed xs = d.suffix)
    (loStart : a.b.start < start) (hiStart : start < 2^64) (stop : a.b.start ≤ d.stop)
    {r : Result} (acc : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (dispatchLog a.b d xs critical) s t ∧
      BelowTable .linuxRV a.b (bytes a s) (bytes a t) ∧
      Accumulator .linuxRV a.b (bytes a t) (if xs = libp2pOid.data.toList then
        ⟨true,start-a.b.start,d.stop-a.b.start⟩ else r) ∧
      ForPolicy a t (decisionPC (if xs = libp2pOid.data.toList then true else
        !critical || ExtUnderstood.understood xs)) d i := by
  obtain ⟨u,path,scope,m,p⟩ := host e c data len lim bits
  have head := Route.block (c := children a.callee) path scope
  have save := acc
  rw [←m] at save
  unfold dispatchLog
  by_cases hostKey : xs = libp2pOid.data.toList
  · simp only [if_pos hostKey] at p ⊢
    obtain ⟨v,sub,eq,q⟩ := relative e p (Nat.le_of_lt loStart) stop save.first
    obtain ⟨t,store,mem,post⟩ := memo e q
    have nz : lo ⟨true,start-a.b.start,d.stop-a.b.start⟩ ≠ 0 ↔ true = true := by
      unfold lo
      dsimp only
      have iff := natWord (i := start-a.b.start) (j := 0) (by omega) (by decide)
      exact ⟨fun _ => rfl,fun _ z => by have := iff.mp z;omega⟩
    obtain ⟨delta,new⟩ := storedResult (r := ⟨true,start-a.b.start,d.stop-a.b.start⟩) e.geometry acc.first nz
    refine ⟨t,head.append (.block (sub.append store) ((relativeScope e).append (memoScope e))),
      ?_,?_,post.ready,post.limit⟩
    · rw [mem,eq,m];exact delta
    · rw [mem,eq,m];exact new
  · simp only [if_neg hostKey] at p ⊢
    obtain ⟨t,more,delta,ac,post⟩ := nonhost e p data len lim save
    rw [m] at delta
    exact ⟨t,head.append more,delta,ac,post⟩

end Quic.CertExts.RISCV64
