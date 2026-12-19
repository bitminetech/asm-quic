import Proofs.QuicFrameStreamARM64Total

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


theorem total (e : Loaded load a) (lease : Lease a) (o : Owned a.input) :
    ∃ t es, Completed (machine os) ⟨a,o⟩ t es := by
  cases result : decoded a.input with
  | none =>
    obtain ⟨t,done⟩ := abortComplete e o result
    exact ⟨t,_,done⟩
  | some h =>
    obtain ⟨s,pre,k⟩ := prepareCall e result
    obtain ⟨ms,plan⟩ := OnStreamFrame.Registered.schedule (snapshot e o k).owned (receiverGeometry e.geometry result)
    obtain ⟨t,done⟩ := receiverComplete e lease o pre k ms plan
    exact ⟨t,_,done⟩

theorem paired {d : Invocation os} {o : Owned a.input} {j : Owned d.input}
    {l : Load os.profile} (e : Loaded load a) (f : Loaded l d) (left : Lease a) (right : Lease d)
    (pub : Public os.profile o j) :
    ∃ t u es, Completed (machine os) ⟨a,o⟩ t es ∧ Completed (machine os) ⟨d,j⟩ u es := by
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
    obtain ⟨ms,plan,plan',log⟩ := Quic.OnStreamFrame.ARM64.history_public
      (ready e left o k).1 (ready f right j b).1 common
    obtain ⟨t,done⟩ := receiverComplete e left o pre k ms plan
    obtain ⟨u,other⟩ := receiverComplete f right j alt b ms plan'
    have runs : childLog e o k ms = childLog f j b ms := log
    have same : fullTrace a (childLog e o k ms) = fullTrace d (childLog f j b ms) := by
      unfold fullTrace prefixLog
      rw [runs,frontEq,pub.buffers]
    exact ⟨t,u,_,done,same.symm ▸ other⟩

theorem verified (os : OS) : Equal (requirements (machine os)) := by
  apply implements (m := (machine os)) deterministic
  · exact fun _ _ h => h.1.geometry
  · exact fun _ a e => total e.1 e.2 a.owned
  · exact fun _ _ _ _ e f pub => paired e.1 f.1 e.2 f.2 pub

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos


end Quic.FrameStream.ARM64
