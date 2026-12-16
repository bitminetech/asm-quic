import Expected.QuicRefAckedX86FindRun
namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered



def findRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es, (RefStream.X86_64.registered (findOS os)).fetched (findLoad l) s es t

end Quic.RefAcked.X86_64
