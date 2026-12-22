import Expected.QuicMaybeKeyUpdateX86Invoke
import Expected.QuicMaybeKeyUpdateX86Program
import Expected.QuicMaybeKeyUpdateMemory
import Expected.QuicPhaseStartX86_64Baseline

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash
open Quic.HkdfExtract (within atByte)
open Quic.KeyUpdate (Args writable)

def updatePC (base : Val) := base - 54080
def timerPC (base : Val) := base + 112
def bottom (s : Cpu) := s.regs.rsp - 1864
def inner (s : Cpu) := s.regs.rsp - 16
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbx,updatePC base+17983,Quic.KeyUpdate.X86_64.childPC (updatePC base)+4230,
    inner s-136+32,inner s-144-136⟩
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def control (s : Cpu) := gate s.regs.rbx s.regs.r15 s.mem.read
def timing (s : Cpu) := clock s.regs.rbx s.regs.r15 s.mem.read

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Start (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 104 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 104, let a := offset base i
    ¬within (bottom s) 1872 a ∧ ¬writable (pointers base s) a ∧ ¬timerWrites s.regs.rbx a
  codeValid : ∀ i < 104, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1864 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, within (bottom s) 1872 a → canonical a = true
  layout : Bounds (bottom s) 1872 s.regs.rbx s.regs.r15

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.r15 = t.regs.r15 ∧
  control s = control t ∧ timing s = timing t ∧ returnPC s = returnPC t ∧
  s.mem.readSize .q (s.regs.rbx+16) = t.mem.readSize .q (t.regs.rbx+16)

end Quic.MaybeKeyUpdate.X86_64
