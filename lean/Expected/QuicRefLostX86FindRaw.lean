import Expected.QuicRefLostX86FindRun
namespace Quic.RefLost.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered



def findRaw {os : OS} (l : Load os.profile) (s t : Cpu) : Prop :=
  ∃ es, (RefStream.X86_64.registered (findOS os)).fetched (findLoad l) s es t

end Quic.RefLost.X86_64
