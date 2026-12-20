import Expected.QuicStreamRefARM64
import Expected.QuicStreamOutRecordCall
import Expected.QuicStreamOutARM64Platform

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline (Region)
open Quic.StreamOut.Registered

abbrev RecordLog := List StreamRef.ARM64.Event

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  text : RefText os.profile a.b
  image : StreamRef.ARM64.HasImage (a.b.child .record) a.initial.mem

def recordChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  let base := a.b.child .record
  withRecord rest (StreamRef.ARM64.Run base) fun s t (es : RecordLog) =>
    StreamRef.ARM64.Entry base s ∧ StreamRef.ARM64.Run base s t ∧
      es = StreamRef.ARM64.trace base s ∧ ∀ event ∈ es, StreamRef.ARM64.FitsTrace base s event

end Quic.StreamOut.ARM64
