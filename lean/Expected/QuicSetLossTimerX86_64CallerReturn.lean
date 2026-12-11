import Expected.QuicSetLossTimerX86_64Caller

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.Linked (Profile)
open Quic.SetLossTimer.Linked (Site)

def restoreCode : List (List UInt8 × Instr) :=
  [([0x41, 0x5f], ⟨.pop .q (.reg .r15), 2⟩), ([0x41, 0x5e], ⟨.pop .q (.reg .r14), 2⟩),
    ([0x41, 0x5d], ⟨.pop .q (.reg .r13), 2⟩), ([0x41, 0x5c], ⟨.pop .q (.reg .r12), 2⟩),
    ([0x5d], ⟨.pop .q (.reg .rbp), 1⟩), ([0x5b], ⟨.pop .q (.reg .rbx), 1⟩),
    ([0xc3], ⟨.ret, 1⟩)]

def tailDecode (b : List UInt8) : Option Instr :=
  match b with
  | [0xe9, a, b, c, d] =>
    some ⟨.jmp (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)), 5⟩
  | [0x48, 0x83, 0xc4, a] => some ⟨.bin .add .q (.reg .rsp) (.imm (a.toBitVec.signExtend 64)), 4⟩
  | [0x48, 0x81, 0xc4, a, b, c, d] =>
    some ⟨.bin .add .q (.reg .rsp) (.imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)), 7⟩
  | _ => (restoreCode.find? (fun item => item.1 == b)).map Prod.snd

def callerAdjustment (site : Site) : List UInt8 × Val :=
  match site.continuation with
  | [0xe9, 0x44, 0x01, 0, 0] => ([0x48, 0x83, 0xc4, 0x48], 72)
  | [0x48, 0x83, 0xc4, a] => (site.continuation, a.toBitVec.signExtend 64)
  | [0x48, 0x81, 0xc4, 0xb8, 0, 0, 0] => (site.continuation, 184)
  | _ => ([], 0)

def callerJoins (site : Site) : Bool := site.continuation == [0xe9, 0x44, 0x01, 0, 0]

def restorePC (link : Val) (site : Site) : Val := if callerJoins site then link + 329 else link

def tailBytes (site : Site) : List (List UInt8) := (callerAdjustment site).1 :: restoreCode.map Prod.fst

def LoadedTail (s : Cpu) (link : Val) (site : Site) : Prop :=
  (callerJoins site = true → callerLoad s link 5 = site.continuation) ∧
  ∀ index : Fin (tailBytes site).length,
    let address := restorePC link site + BitVec.ofNat 64 (((tailBytes site).take index).map List.length).sum
    let bytes := (tailBytes site)[index.val]
    callerLoad s address bytes.length = bytes

inductive CallerReturned : Cpu → List Event → Cpu → Prop where
  | done : CallerReturned s [] s
  | next (live : s.ms = none) (decoded : tailDecode (callerLoad s s.rip i.len) = some i)
      (rest : CallerReturned (step i s) tail t) : CallerReturned s (observe i s :: tail) t

def CallerReturnExpected : Prop :=
  ∀ (p : Profile) (s : Cpu) (slide : Val) (site : Site),
    (p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) →
    site ∈ Relinked.incoming p →
    let link := Relinked.returnPC p slide site
    let spill := s.regs.rsp + (callerAdjustment site).2
    s.rip = link → s.ms = none → LoadedTail s link site →
    canonical (restorePC link site) = true → canonical (s.mem.readSize .q (spill + 48)) = true →
    ∃ trace t, CallerReturned s trace t ∧ trace.length ≤ 9 ∧
      t.ms = none ∧ t.rip = s.mem.readSize .q (spill + 48) ∧
      t.regs.rsp = spill + 56 ∧ t.regs.rax = s.regs.rax ∧ t.mem = s.mem

end Quic.SetLossTimer.X86_64
