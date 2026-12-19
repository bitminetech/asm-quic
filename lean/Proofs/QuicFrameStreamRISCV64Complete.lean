import Proofs.QuicFrameStreamRISCV64Total

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem total (e : Loaded load a) (lease : Lease a) (o : Owned a.input) :
    ∃ t es, Completed machine ⟨a,o⟩ t es := by
  cases result : decoded a.input with
  | none =>
    obtain ⟨t,done⟩ := abortComplete e o result
    exact ⟨t,_,done⟩
  | some h =>
    obtain ⟨s,pre,k⟩ := prepareCall e result
    obtain ⟨ms,plan⟩ := OnStreamFrame.Registered.schedule (snapshot e o k).owned (receiverGeometry e.geometry result)
    obtain ⟨t,done⟩ := receiverComplete e lease o pre k ms plan
    exact ⟨t,_,done⟩

theorem paired {d : Invocation} {o : Owned a.input} {j : Owned d.input}
    {l : Load .linuxRV} (e : Loaded load a) (f : Loaded l d) (left : Lease a) (right : Lease d)
    (pub : Public .linuxRV o j) :
    ∃ t u es, Completed machine ⟨a,o⟩ t es ∧ Completed machine ⟨d,j⟩ u es := by
  have frontEq : beforeLog a = beforeLog d := by
    unfold beforeLog
    rw [pub.tags,pub.header,pub.request,pub.buffers]
  cases result : decoded a.input with
  | none =>
    obtain ⟨t,done⟩ := abortComplete e o result
    obtain ⟨u,other⟩ := abortComplete f j (pub.header.symm.trans result)
    have same : shortTrace a = shortTrace d := by unfold shortTrace; rw [frontEq,pub.buffers]
    exact ⟨t,u,_,done,same.symm ▸ other⟩
  | some h =>
    obtain ⟨s,pre,k⟩ := prepareCall e result
    obtain ⟨v,alt,b⟩ := prepareCall f (pub.header.symm.trans result)
    have common := pub.receiver h _ _ (snapshot e o k) (snapshot f j b)
    obtain ⟨ms,plan,plan',log⟩ := Quic.OnStreamFrame.RISCV64.history_public
      (ready e left o k).1 (ready f right j b).1 common
    obtain ⟨t,done⟩ := receiverComplete e left o pre k ms plan
    obtain ⟨u,other⟩ := receiverComplete f right j alt b ms plan'
    have runs : childLog e o k ms = childLog f j b ms := log
    have same : fullTrace a (childLog e o k ms) = fullTrace d (childLog f j b ms) := by
      unfold fullTrace prefixLog
      rw [runs,frontEq,pub.buffers]
    exact ⟨t,u,_,done,same.symm ▸ other⟩

theorem verified : Equal (requirements machine) := by
  apply implements (m := machine) deterministic
  · exact fun _ _ h => h.1.geometry
  · exact fun _ a e => total e.1 e.2 a.owned
  · exact fun _ _ _ _ e f pub => paired e.1 f.1 e.2 f.2 pub

theorem linux_equal : LinuxExpected := verified


end Quic.FrameStream.RISCV64
