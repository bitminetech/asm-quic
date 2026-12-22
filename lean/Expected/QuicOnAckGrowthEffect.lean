import Expected.QuicOnAckGrowthLink

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)
open Quic.CCAcked (updatesWindow)
structure GrowthInput where
  prior : CCAcked.CongestionState
  sent : Address
  size : Address
  underused : Address

def growthInput (b : Buffers) (m : Bytes) (row : Receipt) (f : Address) : GrowthInput :=
  ⟨CCAcked.snapshot (wordAt m) (growthPtr b),row.time,row.info &&& 65535,f⟩

def GrowthInput.apply {M : Type} (write : M → Address → M) (m : M) (x : GrowthInput) :=
  if x.underused = 0 then
    if updatesWindow x.prior x.sent x.size then
      write m (CCAcked.transition x.prior x.sent x.size).state.window
    else m
  else m

def growthEffect (b : Buffers) (m : Bytes) (row : Receipt) (f : Address) :=
  (growthInput b m row f).apply (fun u => written u (growthPtr b)) m

end Quic.OnAck.Registered
