import Proofs.QuicStateSizeX86Memory

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 360000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

def pre0 (_b : Address) (s : Cpu) := s
def m1 (_b : Address) (s : Cpu) := s.mem.writeSize .q (addr (work s) 136) s.regs.rbx
def pre1 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 136) }, rip := addr b 1, mem := (m1 b s) }
def m2 (b : Address) (s : Cpu) := (m1 b s).writeSize .q (addr (work s) 128) s.regs.rbp
def pre2 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 128) }, rip := addr b 2, mem := (m2 b s) }
def m3 (b : Address) (s : Cpu) := (m2 b s).writeSize .q (addr (work s) 120) s.regs.r12
def pre3 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 120) }, rip := addr b 4, mem := (m3 b s) }
def m4 (b : Address) (s : Cpu) := (m3 b s).writeSize .q (addr (work s) 112) s.regs.r13
def pre4 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 112) }, rip := addr b 6, mem := (m4 b s) }
def m5 (b : Address) (s : Cpu) := (m4 b s).writeSize .q (addr (work s) 104) s.regs.r14
def pre5 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 104) }, rip := addr b 8, mem := (m5 b s) }
def m6 (b : Address) (s : Cpu) := (m5 b s).writeSize .q (addr (work s) 96) s.regs.r15
def pre6 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 96) }, rip := addr b 10, mem := (m6 b s) }
def pre7 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8) }, rip := addr b 14, mem := (m6 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def pre8 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8), rbx := s.regs.rsi }, rip := addr b 17, mem := (m6 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def pre9 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8), rbx := s.regs.rsi, rsi := (addr (work s) 40) }, rip := addr b 22, mem := (m6 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def pre10 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8), rbx := s.regs.rsi, rsi := (addr (work s) 40), rdx := (addr (work s) 56) }, rip := addr b 27, mem := (m6 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def m11 (b : Address) (s : Cpu) := (m6 b s).writeSize .q (addr (work s) 40) 192
def pre11 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8), rbx := s.regs.rsi, rsi := (addr (work s) 40), rdx := (addr (work s) 56) }, rip := addr b 34, mem := (m11 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def m12 (b : Address) (s : Cpu) := (m11 b s).writeSize .q (addr (work s) 48) 32
def pre12 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 8), rbx := s.regs.rsi, rsi := (addr (work s) 40), rdx := (addr (work s) 56) }, rip := addr b 42, mem := (m12 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
def m13 (b : Address) (s : Cpu) := (m12 b s).writeSize .q (addr (work s) 0) (addr b 47)
def pre13 (b : Address) (s : Cpu) :=
  { s with regs := { s.regs with rsp := (addr (work s) 0), rbx := s.regs.rsi, rsi := (addr (work s) 40), rdx := (addr (work s) 56) }, rip := b+47-415, mem := (m13 b s), flags := Flags.sub .q (addr (work s) 96) 88 s.flags }
abbrev child := pre13

theorem preStep0 (b : Address) (s : Cpu) : scalar b (pre0 b s) 0 = (pre1 b s) := by
  have eq : s.regs.rsp - 8 = (addr (work s) 136) := by unfold addr work; bv_omega
  change atPC b 1 (store (write (pre0 b s) .rsp (s.regs.rsp - 8)) .q (s.regs.rsp - 8) s.regs.rbx) = _
  rw [eq]; rfl

theorem preStep1 (b : Address) (s : Cpu) : scalar b (pre1 b s) 1 = (pre2 b s) := by
  have eq : (addr (work s) 136) - 8 = (addr (work s) 128) := by unfold addr work; bv_omega
  change atPC b 2 (store (write (pre1 b s) .rsp ((addr (work s) 136) - 8)) .q ((addr (work s) 136) - 8) s.regs.rbp) = _
  rw [eq]; rfl

theorem preStep2 (b : Address) (s : Cpu) : scalar b (pre2 b s) 2 = (pre3 b s) := by
  have eq : (addr (work s) 128) - 8 = (addr (work s) 120) := by unfold addr work; bv_omega
  change atPC b 4 (store (write (pre2 b s) .rsp ((addr (work s) 128) - 8)) .q ((addr (work s) 128) - 8) s.regs.r12) = _
  rw [eq]; rfl

theorem preStep3 (b : Address) (s : Cpu) : scalar b (pre3 b s) 4 = (pre4 b s) := by
  have eq : (addr (work s) 120) - 8 = (addr (work s) 112) := by unfold addr work; bv_omega
  change atPC b 6 (store (write (pre3 b s) .rsp ((addr (work s) 120) - 8)) .q ((addr (work s) 120) - 8) s.regs.r13) = _
  rw [eq]; rfl

theorem preStep4 (b : Address) (s : Cpu) : scalar b (pre4 b s) 6 = (pre5 b s) := by
  have eq : (addr (work s) 112) - 8 = (addr (work s) 104) := by unfold addr work; bv_omega
  change atPC b 8 (store (write (pre4 b s) .rsp ((addr (work s) 112) - 8)) .q ((addr (work s) 112) - 8) s.regs.r14) = _
  rw [eq]; rfl

theorem preStep5 (b : Address) (s : Cpu) : scalar b (pre5 b s) 8 = (pre6 b s) := by
  have eq : (addr (work s) 104) - 8 = (addr (work s) 96) := by unfold addr work; bv_omega
  change atPC b 10 (store (write (pre5 b s) .rsp ((addr (work s) 104) - 8)) .q ((addr (work s) 104) - 8) s.regs.r15) = _
  rw [eq]; rfl

theorem preStep6 (b : Address) (s : Cpu) : scalar b (pre6 b s) 10 = (pre7 b s) := by
  have eq : (addr (work s) 96) - 88 = (addr (work s) 8) := by unfold addr work; bv_omega
  change atPC b 14 (write (cmp (pre6 b s) .q (addr (work s) 96) 88) .rsp ((addr (work s) 96) - 88)) = _
  rw [eq]; rfl

theorem preStep7 (b : Address) (s : Cpu) : scalar b (pre7 b s) 14 = (pre8 b s) := by
  rfl

theorem preStep8 (b : Address) (s : Cpu) : scalar b (pre8 b s) 17 = (pre9 b s) := by
  have eq : (addr (work s) 8) + 32 = (addr (work s) 40) := by unfold addr work; bv_omega
  change atPC b 22 (write (pre8 b s) .rsi ((addr (work s) 8) + 32)) = _
  rw [eq]; rfl

theorem preStep9 (b : Address) (s : Cpu) : scalar b (pre9 b s) 22 = (pre10 b s) := by
  have eq : (addr (work s) 8) + 48 = (addr (work s) 56) := by unfold addr work; bv_omega
  change atPC b 27 (write (pre9 b s) .rdx ((addr (work s) 8) + 48)) = _
  rw [eq]; rfl

theorem preStep10 (b : Address) (s : Cpu) : scalar b (pre10 b s) 27 = (pre11 b s) := by
  rfl

theorem preStep11 (b : Address) (s : Cpu) : scalar b (pre11 b s) 34 = (pre12 b s) := by
  have eq : (addr (work s) 40) + 8 = (addr (work s) 48) := by unfold addr work; bv_omega
  change atPC b 42 (store (pre11 b s) .q ((addr (work s) 40) + 8) 32) = _
  rw [eq]; rfl

theorem preStep12 (b : Address) (s : Cpu) : scalar b (pre12 b s) 42 = (pre13 b s) := by
  have eq : (addr (work s) 8) - 8 = (addr (work s) 0) := by unfold addr work; bv_omega
  change { (pre12 b s) with regs := (pre12 b s).regs.set .rsp ((addr (work s) 8) - 8), rip := b+47-415, mem := (pre12 b s).mem.writeSize .q ((addr (work s) 8) - 8) (addr b 47) } = _
  rw [eq]; rfl

theorem preSafe0 (b : Address) (s : Cpu) :
    MemoryFrame (scratch s).Contains s.mem (pre0 b s).mem := .refl _ _

theorem preSafe1 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre1 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe0 l.actualEntry a.cpu) 136 (by decide) a.cpu.regs.rbx

theorem preSafe2 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre2 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe1 e) 128 (by decide) a.cpu.regs.rbp

theorem preSafe3 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre3 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe2 e) 120 (by decide) a.cpu.regs.r12

theorem preSafe4 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre4 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe3 e) 112 (by decide) a.cpu.regs.r13

theorem preSafe5 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre5 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe4 e) 104 (by decide) a.cpu.regs.r14

theorem preSafe6 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre6 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe5 e) 96 (by decide) a.cpu.regs.r15

theorem preSafe7 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre7 l.actualEntry a.cpu).mem :=
  (preSafe6 e)

theorem preSafe8 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre8 l.actualEntry a.cpu).mem :=
  (preSafe7 e)

theorem preSafe9 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre9 l.actualEntry a.cpu).mem :=
  (preSafe8 e)

theorem preSafe10 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre10 l.actualEntry a.cpu).mem :=
  (preSafe9 e)

theorem preSafe11 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre11 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe10 e) 40 (by decide) 192

theorem preSafe12 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre12 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe11 e) 48 (by decide) 32

theorem preSafe13 (e : Entry os l a) :
    MemoryFrame (scratch a.cpu).Contains a.cpu.mem (pre13 l.actualEntry a.cpu).mem :=
  stored (scratchValid e) (preSafe12 e) 0 (by decide) (addr l.actualEntry 47)

end Quic.StateSize.X86_64
