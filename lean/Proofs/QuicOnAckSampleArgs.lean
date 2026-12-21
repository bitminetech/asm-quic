import Proofs.QuicOnAckTimeSet
import Expected.QuicRTTSampleContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

def latestSlot : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 16
  | .linuxRV => 128
  | _ => 48

def latestPtr (p : Profile) (b : Buffers) := cell p b (latestSlot p)
def delayPtr (p : Profile) (b : Buffers) := cell p b (latestSlot p+8)

def sampleSlots (p : Profile) (v w : Address) (slots : List (Nat × Address)) :=
  (latestSlot p+8,w)::(latestSlot p,v)::slots

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)} {v w : Address}

theorem Installed.dropSample (h : Installed p b m t (sampleSlots p v w slots)) :
    Installed p b m t slots :=
  ⟨h.outside,fun _ _ h' => h.value _ _ (.tail _ (.tail _ h')),
    fun _ _ h' => h.aligned _ _ (.tail _ (.tail _ h'))⟩

end Quic.OnAck.Registered
