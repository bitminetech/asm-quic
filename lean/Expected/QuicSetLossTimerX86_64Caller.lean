import Expected.QuicSetLossTimerRelinked
import Expected.QuicSetLossTimerX86_64

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.Linked (Site)

def callerSetupBytes : List UInt8 :=
  [0x48, 0x89, 0xdf, 0x49, 0x8d, 0xb7, 0xd0, 0, 0, 0]

def callerLoad (s : Cpu) (pc : Val) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (s.mem.read (pc + BitVec.ofNat 64 i)))

def callerDecode (b : List UInt8) : Option Instr :=
  match b with
  | [0x48, 0x89, 0xdf] => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | [0x49, 0x8d, 0xb7, 0xd0, 0, 0, 0] => some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩
  | [0xe8, a, b, c, d] =>
    some ⟨.call (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)), 5⟩
  | _ => none

inductive CallerFetched : Cpu → List (Nat × Event) → Cpu → Prop where
  | done : CallerFetched s [] s
  | next (live : s.ms = none) (decoded : callerDecode (callerLoad s s.rip n) = some i)
      (tail : CallerFetched (step i s) ts t) :
      CallerFetched s ((n, observe i s) :: ts) t

def CallerExpected : Prop :=
  ∀ (p : Profile) (s : Cpu) (slide : Val) (site : Site),
    (p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) →
    site ∈ Relinked.incoming p →
    let pc := Relinked.callPC p slide site
    let target := Relinked.entry p + slide
    let link := Relinked.returnPC p slide site
    let sp := s.regs.rsp - 8
    s.ms = none → s.rip = pc - 10 →
    callerLoad s (pc - 10) 3 = callerSetupBytes.take 3 →
    callerLoad s (pc - 7) 7 = callerSetupBytes.drop 3 →
    callerLoad s pc 5 = site.call →
    canonical target = true →
    ∃ t, CallerFetched s [(3, (pc - 10, none, none)), (7, (pc - 7, none, none)),
      (5, (pc, none, some (sp, 8)))] t ∧
      t.ms = none ∧ t.rip = target ∧
      t.regs = { s.regs with rdi := s.regs.rbx, rsi := s.regs.r15 + 208, rsp := sp } ∧
      t.mem = s.mem.writeSize .q sp link

end Quic.SetLossTimer.X86_64
