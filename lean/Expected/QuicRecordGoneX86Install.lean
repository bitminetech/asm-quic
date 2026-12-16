import Expected.QuicRecordGoneX86Handlers

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

variable {os : OS} {l : Load os.profile}

structure AckImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((ackBuffers (buffers a) d).code os.profile)
  image : readsImage a.initial.mem.read (d.load .ack).actualEntry RefAcked.Registered.x86Image
  executable : ∀ v, ((ackBuffers (buffers a) d).code os.profile).Contains v → a.executable v ∧ canonical v = true

structure LossImage (a : Invocation os) (d : Children l) : Prop where
  installed : Installed os.profile (buffers a) ((lossBuffers (buffers a) d).code os.profile)
  image : readsImage a.initial.mem.read (d.load .loss).actualEntry RefLost.Registered.x86Image
  executable : ∀ v, ((lossBuffers (buffers a) d).code os.profile).Contains v → a.executable v ∧ canonical v = true

end Quic.RecordGone.X86_64