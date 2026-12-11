import Expected.QuicSetLossTimerRelinked
import Expected.QuicSetLossTimerARM64

namespace Quic.SetLossTimer.ARM64
open Arm64
open Quic.PTOPeriod.ARM64 (ptr)
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.Linked (Site)

def callerWord (b : List UInt8) : BitVec 32 :=
  match b with
  | [a, b, c, d] => d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec
  | _ => 0

def CallerCode (m : Memory) (pc : Word) (word : BitVec 32) : Prop :=
  pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = word

def CallerExpected : Prop :=
  ∀ (p : Profile) (s : State) (slide : Word) (site : Site),
    (p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm) →
    site ∈ Relinked.incoming p →
    let pc := Relinked.callPC p slide site
    let target := Relinked.entry p + slide
    let link := Relinked.returnPC p slide site
    s.status = .Running → s.pc = pc - 8 →
    CallerCode s.mem (pc - 8) 0xaa1303e0 →
    CallerCode s.mem (pc - 4) 0x91034361 →
    CallerCode s.mem pc (callerWord site.call) →
    ∃ t, Fetched (program target) s [(pc - 8, [], []), (pc - 4, [], []), (pc, [], [])] t ∧
      t.status = .Running ∧ t.pc = target ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      ptr t 0 = ptr s 19 ∧ ptr t 1 = ptr s 27 + 208 ∧ ptr t 30 = link

end Quic.SetLossTimer.ARM64
