import Expected.QuicActionARM64
import Expected.QuicSendVNARM64Program
import Expected.QuicSendVNGeometry

namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64

abbrev OS := Quic.Action.ARM64.OS
def disp : OS → Address | .windows => -33228 | _ => 75124
def shaPC (os : OS) (base : Address) := Quic.Random.ARM64.shaPC (randomPC base) (disp os)
def pointers (s : State) : Pointers := ⟨reg s 0,reg s 23,reg s 27,reg s 28⟩
def data (s : State) := layout s.mem.read64 (pointers s)
def stack (s : State) := s.sp - 144
def slotAddr (a : Address) (i : Nat) := offset a (8 * i)
def stackFree (s : State) (p : Address) := p.toNat < s.sp.toNat - 768 ∨ s.sp.toNat ≤ p.toNat
def free (s : State) := Clear (pointers s) (data s) (stackFree s)
def Readable (m : Memory) (a : Address) (n : Nat) :=
  ∀ i k, i+k ≤ n → m.canRead (offset a i) k = true

structure Entry (os : OS) (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 768 ≤ s.sp.toNat
  geometry : Geometry s.mem.read64 (pointers s) (data s) (stackFree s) (fun _ => True)
  headerRead : Readable s.mem (pointers s).header 32
  scratchRead : Readable s.mem (pointers s).scratch 16
  eventRead : Readable s.mem (pointers s).event 56
  dcidRead : Readable s.mem (data s).dcid (data s).d
  scidRead : Readable s.mem (data s).scid (data s).s
  keyRead : Readable s.mem ((pointers s).node+224) 40
  ctrWrite : s.mem.canWrite ((pointers s).node+256) 8 = true
  listRead : Readable s.mem (data s).actions (data s).extent
  listWrite : ∀ i k, i+k ≤ (data s).extent → s.mem.canWrite (offset (data s).actions i) k = true
  codeEnd : base.toNat + 500 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 500, free s (offset base i)
  link : ActionLink os.profile (actionPC base) (base+80)
  actionEnd : (actionPC base).toNat + Quic.Action.Registered.imageArm.length ≤ 2^64
  actionCode : Quic.Action.ARM64.HasImage (actionPC base) s.mem
  actionFree : ∀ i < Quic.Action.Registered.imageArm.length, free s (offset (actionPC base) i)
  randomEnd : (randomPC base).toNat + 264 ≤ 2^64
  randomCode : Quic.Random.ARM64.HasImage (randomPC base) (disp os) s.mem
  randomFree : ∀ i < 264, free s (offset (randomPC base) i)
  shaExtent : (shaPC os base).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (shaPC os base)).CodeLoaded s.mem
  shaFree : ∀ p, Native.inside p (shaPC os base) 896 → free s p
  copyExtent : (copyPC base).toNat + 56 ≤ 2^64
  copyLoaded : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, free s (offset (copyPC base) i)
  stackRead : Readable s.mem (s.sp-768) 768
  stackWrite : ∀ i k, i+k ≤ 768 → s.mem.canWrite (offset (s.sp-768) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ pointers s = pointers t ∧ data s = data t ∧ reg s 30 = reg t 30

end Quic.SendVN.ARM64
