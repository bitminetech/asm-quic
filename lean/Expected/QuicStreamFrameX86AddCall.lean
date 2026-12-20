import Expected.QuicAddRefX86_64
import Expected.QuicStreamFrameAddCall
import Expected.QuicStreamFrameX86Platform

namespace Quic.StreamFrame.X86_64

open X86
open Quic.Baseline (Region)
open Quic.StreamFrame.Registered

abbrev AddLog := List AddRef.X86_64.Event

structure AddImage {os : OS} (a : Invocation os) : Prop where
  text : AddText os.profile a.b
  executable : ∀ v, (addCode os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : AddRef.X86_64.memoryImage (a.b.child .append) a.initial.mem = AddRef.X86_64.byteImage

def addChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  let base := a.b.child .append
  withAppend rest (AddRef.X86_64.Run base) fun s t (es : AddLog) =>
    AddRef.X86_64.Entry base s ∧ AddRef.X86_64.Run base s t ∧
      es = AddRef.X86_64.trace s ∧ ∀ event ∈ es, AddRef.X86_64.FitsTrace base s event

end Quic.StreamFrame.X86_64
