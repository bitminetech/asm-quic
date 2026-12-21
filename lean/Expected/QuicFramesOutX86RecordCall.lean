import Expected.QuicAddRefX86_64
import Expected.QuicFramesOutRecordCall
import Expected.QuicFramesOutX86Platform

namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline (Region)
open Quic.FramesOut.Registered

abbrev RecordLog := List AddRef.X86_64.Event

structure RecordImage {os : OS} (a : Invocation os) : Prop where
  text : RefText os.profile a.b
  executable : ∀ v, (refCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : AddRef.X86_64.memoryImage (a.b.child .record) a.initial.mem = AddRef.X86_64.byteImage

def recordChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  let base := a.b.child .record
  withRecord rest (AddRef.X86_64.Run base) fun s t (es : RecordLog) =>
    AddRef.X86_64.Entry base s ∧ AddRef.X86_64.Run base s t ∧
      es = AddRef.X86_64.trace s ∧ ∀ event ∈ es, AddRef.X86_64.FitsTrace base s event

end Quic.FramesOut.X86_64
