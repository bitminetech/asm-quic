import Proofs.QuicCertExtsARM64Nonhost

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}

open EthLib.Networking.Libp2p.Tls (libp2pOid)

def dispatchLog (b : Buffers) (os : OS) (d : Target) (xs : Key) (critical : Bool) :=
  (hostLog b d xs).map Observation.step ++
    if xs = libp2pOid.data.toList then (relativeLog b os ++ memoLog b os).map Observation.step
    else nonhostLog b os d xs critical

theorem dispatchBound (b : Buffers) (os : OS) (d : Target) (xs : Key) (critical : Bool) :
    cost (dispatchLog b os d xs critical) ≤ 76 := by
  rw [dispatchLog,cost_append,cost_steps]
  rw [show 76 = 16+60 from rfl]
  apply Nat.add_le_add (hostBound b d xs)
  split
  · rw [cost_steps];exact (show 5 ≤ 60 by decide)
  · exact nonhostBound _ os _ _ _

theorem dispatch (e : Loaded load a) (c : Posted a s 552 d i start critical)
    {xs : Key} (data : Series a.b (original a) d.pos xs) (len : xs.length = d.width)
    (lim : d.width ≤ 2048) (bits : packed xs = d.suffix)
    (loStart : a.b.start < start) (hiStart : start < 2^64) (stop : a.b.start ≤ d.stop)
    {r : Result} (acc : Accumulator os.profile a.b (bytes s.mem) r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (dispatchLog a.b os d xs critical) s t ∧
      BelowTable os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Accumulator os.profile a.b (bytes t.mem) (if xs = libp2pOid.data.toList then
        ⟨true,start-a.b.start,d.stop-a.b.start⟩ else r) ∧
      ForPolicy a t (decisionPC (if xs = libp2pOid.data.toList then true else
        !critical || ExtUnderstood.understood xs)) d i := by
  obtain ⟨u,path,scope,m,p⟩ := host e c data len lim bits
  have head := Route.block (c := children os a.callee) path scope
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

end Quic.CertExts.ARM64
