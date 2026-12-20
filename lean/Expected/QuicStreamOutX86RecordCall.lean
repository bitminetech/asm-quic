import Expected.QuicStreamRefX86_64
import Expected.QuicStreamOutRecordCall
import Expected.QuicStreamOutX86Platform

namespace Quic.StreamOut.X86_64

open X86
open Quic.Baseline (Region)
open Quic.StreamOut.Registered

abbrev RecordLog := List StreamRef.X86_64.Event

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  text : RefText os.profile a.b
  executable : ∀ v, (refCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : StreamRef.X86_64.memoryImage (a.b.child .record) a.initial.mem = StreamRef.X86_64.byteImage

def recordChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  let base := a.b.child .record
  withRecord rest (StreamRef.X86_64.Run base) fun s t (es : RecordLog) =>
    StreamRef.X86_64.Entry base s ∧ StreamRef.X86_64.Run base s t ∧
      es = StreamRef.X86_64.trace s ∧ ∀ event ∈ es, StreamRef.X86_64.FitsTrace base s event

end Quic.StreamOut.X86_64
