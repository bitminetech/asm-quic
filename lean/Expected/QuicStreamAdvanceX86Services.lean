import Expected.QuicStreamAdvanceX86
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveX86Baseline

namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

structure Services {os : OS} (a : Invocation os) (d : Load os.profile) : Prop where
  linked : removeLoad a.caller d
  code : Quic.RangesRemove.X86_64.HasImage d.actualEntry a.initial.mem

end Quic.StreamAdvance.X86_64
