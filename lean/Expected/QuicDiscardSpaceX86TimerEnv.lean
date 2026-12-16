import Expected.QuicDiscardSpaceTimerImage
import Expected.QuicSetLossTimerRFCX86_64Baseline
import Expected.QuicDiscardSpaceX86Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceX86

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered


open Quic.SetLossTimer.RFC9002.X86_64 (spaceBase ptoBase lookupAt statusAt clampAt periodContinuation)

structure TimerTargets (base ret : Val) : Prop where
  space : canonical (spaceBase base) = true
  continuation : canonical (base + 48) = true
  branch : canonical (base + 69) = true
  loop : canonical (base + 27) = true
  spaceReturn : canonical (lookupAt base true 21) = true
  tryPto : canonical (base + 225) = true
  skipPto : canonical (base + 295) = true
  again : canonical (base + 166) = true
  statusTarget : ∀ anti, canonical (statusAt base anti 12) = true
  ready : ∀ anti, canonical (statusAt base anti 19) = true
  addTarget : ∀ anti, canonical (clampAt base anti 8) = true
  doneTarget : ∀ anti, canonical (clampAt base anti 15) = true
  creditFallthrough : canonical (base + 164) = true
  commit : canonical (base + 422) = true
  target : canonical (ptoBase base) = true
  periodReturn : ∀ anti, canonical (periodContinuation base anti) = true
  resume : canonical ret = true

structure TimerEnv {os : OS} {l : Load os.profile} {d : Children l} (a : Invocation os) (u : TimerPlacement d) : Prop where
  image : TimerImage (buffers a) u a.initial.mem.read (a.executable)
  timer : SetLossTimer.RFC9002.X86_64.memoryImage u.load.base a.initial.mem = SetLossTimer.RFC9002.X86_64.image
  space : Space.X86_64.memoryImage (spaceBase u.load.base) a.initial.mem = Space.Registered.image .linuxX86
  period : PTOPeriodUncapped.X86_64.memoryImage (ptoBase u.load.base) a.initial.mem =
    PTOPeriodUncapped.X86_64.byteImage
  code : ∀ i < PTOPeriodUncapped.X86_64.byteImage.length,
    let v := ptoBase u.load.base + BitVec.ofNat 64 i
    a.executable v ∧ canonical v = true
  targets : TimerTargets u.load.base u.load.ret

end Quic.DiscardSpace.Machine.X86_64
