import Expected.QuicAddRefARM64
import Expected.QuicStreamFrameAddCall
import Expected.QuicStreamFrameARM64Platform

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline (Region)
open Quic.StreamFrame.Registered

abbrev AddLog := List AddRef.ARM64.Event

structure AddImage {os : OS} (a : Invocation os) : Prop where
  text : AddText os.profile a.b
  image : AddRef.ARM64.HasImage (a.b.child .append) a.initial.mem

def addChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  let base := a.b.child .append
  withAppend rest (AddRef.ARM64.Run base) fun s t (es : AddLog) =>
    AddRef.ARM64.Entry base s ∧ AddRef.ARM64.Run base s t ∧
      es = AddRef.ARM64.trace base s ∧ ∀ event ∈ es, AddRef.ARM64.FitsTrace base s event

end Quic.StreamFrame.ARM64
