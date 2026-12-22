import Expected.QuicRandomX86Entry

namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def scratchFree (s : Cpu) (p : Val) := outside p (s.regs.rsp.toNat-712) 664

def saved (s : Cpu) :=
  let m := s.mem.writeSize .q (s.regs.rsp-8) s.regs.rbx
  let m := m.writeSize .q (s.regs.rsp-16) s.regs.rbp
  let m := m.writeSize .q (s.regs.rsp-24) s.regs.r12
  let m := m.writeSize .q (s.regs.rsp-32) s.regs.r13
  let m := m.writeSize .q (s.regs.rsp-40) s.regs.r14
  m.writeSize .q (s.regs.rsp-48) s.regs.r15

def Stable (s : Cpu) (m : Mem) :=
  ∀ p, scratchFree s p → counterFree s p → dstFree s p → m.read p = (saved s).read p

structure Head (base : Val) (s : Cpu) (off n : Nat) (t : Cpu) : Prop where
  pc : t.rip = base+23
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-200
  node : t.regs.r15 = s.regs.r15
  cursor : t.regs.rbp = offset (dst s) off
  count : t.regs.r12 = BitVec.ofNat 64 n
  extent : off+n = size s
  stable : Stable s t.mem

structure Round where
  input : List Event
  sha : List Crypto.X86_64.Event
  selectPath : List Event
  copy : Option (List Quic.Copy.X86_64.Event)
  resume : List Event

def Transfer (base : Val) (log : Option (List Quic.Copy.X86_64.Event)) (s t : Cpu) :=
  match log with
  | none => s = t
  | some events => Quic.Copy.X86_64.Executes (copyPC base) events s t ∧ events.length ≤ 36

def Pass (win : Bool) (base : Val) (t : Cpu) (log : Round) (u : Cpu) :=
  ∃ a b c d, Path base t log.input a ∧ log.input.length = 20 ∧
    Crypto.X86_64.ObservedExecution (shaPC win base) a log.sha b ∧
    Crypto.X86_64.returnAt (shaPC win base) log.sha.length a = some b ∧
    log.sha.length = Native.steps 40 ∧
    Path base b log.selectPath c ∧ log.selectPath.length ≤ 48 ∧
    Transfer base log.copy c d ∧ Path base d log.resume u ∧ log.resume.length ≤ 5

def model (win : Bool) (base : Val) (s : Cpu) : Loop Cpu Round where
  key := collect s.mem.read (key s) 32
  count t := t.mem.readSize .q (counter s)
  byte t i := UInt8.ofBitVec (t.mem.read (offset (dst s) i))
  head := Head base s
  pass := Pass win base

def Run (win : Bool) (base : Val) (s : Cpu) (before : List Event) (rounds : List Round)
    (after : List Event) :=
  ∃ a b out, Path base s before a ∧ before.length = 9 ∧
    (model win base s).Runs a rounds b ∧ rounds.length = (size s+31)/32 ∧
    Path base b after out ∧ after.length = 10 ∧
    out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧ out.ms = none ∧
    nonvolatile out = nonvolatile s ∧
    Effect s.mem.read out.mem.read (s.mem.readSize .q) (out.mem.readSize .q) (key s) (dst s) (size s) ∧
    (∀ p, outside p (s.regs.rsp.toNat-712) 712 → counterFree s p → dstFree s p →
      out.mem.read p = s.mem.read p)

def EqualAt (win : Bool) (base : Val) :=
  ∀ s t, Entry win base s → Entry win base t → Public s t →
    ∃ before body after, Run win base s before body after ∧ Run win base t before body after

end Quic.Random.X86_64
