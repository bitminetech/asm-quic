import Expected.QuicSlotBaseline
import Expected.QuicSlotX86Integration

noncomputable section
namespace Quic.Slot.X86_64

open X86
open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits)
open Quic.Slot.Registered

inductive OS where | linux | windows | macos
def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def ptrs (s : Cpu) : Pointers :=
  ⟨s.regs.r8, s.regs.rdi, s.regs.rsi,
   s.regs.rdx, s.regs.rcx, s.regs.r9, s.regs.rsp⟩

def values (s : Cpu) : Inputs :=
  ⟨table s, count s, stride s, handle s, project s⟩

structure Ready (os : OS) (l : Load os.profile) (k : TableKind) (s : Cpu) : Prop where
  entry : Entry l.actualEntry s
  target : s.mem.readSize .q s.regs.rsp = l.actualCall + 5
  linked : LinkedCall os.profile l s.mem.read (fun a n => (Region.mk a n).Valid)
    k s.regs.r8 (s.regs.rsp + 8)
    s.regs.rdi s.regs.rsi s.regs.rdx
    s.regs.rcx s.regs.r9

def registered (os : OS) : Machine os.profile where
  Input := Cpu
  State := Cpu
  ptr := ptrs
  values := values
  ready := Ready os
  runs := fun l s trace t => Complete l.actualEntry s trace t
  status := fun t => some t.regs.rax
  bytes := ByteEffects
  returned := ReturnEffects
  regions := DataRegions
  integration := CallerExpected

def LinuxExpected : Prop := Equal (Registered.requirements (registered .linux))
def WindowsExpected : Prop := Equal (Registered.requirements (registered .windows))
def MacosExpected : Prop := Equal (Registered.requirements (registered .macos))

end Quic.Slot.X86_64
