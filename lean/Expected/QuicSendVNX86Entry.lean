import Expected.QuicActionX86_64
import Expected.QuicSendVNX86Program
import Expected.QuicSendVNGeometry

namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.SendVN.Registered

abbrev OS := Quic.Action.X86_64.OS
def win : OS → Bool | .windows => true | _ => false
def shaPC (os : OS) (base : Val) := Quic.Random.X86_64.shaPC (win os) (randomPC base)
def pointers (s : Cpu) : Pointers := ⟨s.regs.rdi,s.regs.rsi,s.regs.r15,s.regs.r14⟩
def data (s : Cpu) := layout (s.mem.readSize .q) (pointers s)
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 856) 864
def free (s : Cpu) := Clear (pointers s) (data s) (stackFree s)
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 376 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 376, free s (offset base i)
  codeValid : ∀ i < 376, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 856 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  geometry : Geometry (s.mem.readSize .q) (pointers s) (data s) (stackFree s) (fun a => canonical a = true)
  link : ActionLink os.profile (actionPC base) (base+69)
  actionEnd : (actionPC base).toNat + 84 ≤ 2^64
  actionCode : ∀ i < 84, let a := offset (actionPC base) i
    s.mem.read a = Quic.Action.Registered.imageX86[i]!.toBitVec ∧ free s a ∧ canonical a = true
  randomEnd : (randomPC base).toNat + 263 ≤ 2^64
  randomCode : readsImage s.mem.read (randomPC base) (Quic.Random.X86_64.text (win os))
  randomSeparate : ∀ i < 263, free s (offset (randomPC base) i) ∧ canonical (offset (randomPC base) i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (offset (copyPC base) i) ∧ canonical (offset (copyPC base) i) = true
  shaLoaded : Crypto.X86_64.ImageLoaded (shaPC os base) s.mem
  shaEnd : (shaPC os base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (shaPC os base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (shaPC os base) Crypto.X86_64.image.size → free s p

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ pointers s = pointers t ∧ data s = data t ∧ returnPC s = returnPC t

end Quic.SendVN.X86_64
