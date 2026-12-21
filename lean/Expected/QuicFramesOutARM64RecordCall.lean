import Expected.QuicAddRefARM64
import Expected.QuicFramesOutRecordCall
import Expected.QuicFramesOutARM64Platform

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline (Region)
open Quic.FramesOut.Registered

abbrev RecordLog := List AddRef.ARM64.Event

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  text : RefText os.profile a.b
  image : AddRef.ARM64.HasImage (a.b.child .record) a.initial.mem

def recordChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  let base := a.b.child .record
  withRecord rest (AddRef.ARM64.Run base) fun s t (es : RecordLog) =>
    AddRef.ARM64.Entry base s ∧ AddRef.ARM64.Run base s t ∧
      es = AddRef.ARM64.trace base s ∧ ∀ event ∈ es, AddRef.ARM64.FitsTrace base s event

end Quic.FramesOut.ARM64
