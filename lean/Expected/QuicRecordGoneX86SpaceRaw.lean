import Expected.QuicRecordGoneX86SpaceRun
namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered



def spaceRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es, (Space.X86_64.registered (spaceOS os)).fetched (spaceLoad l) s es t

end Quic.RecordGone.X86_64
