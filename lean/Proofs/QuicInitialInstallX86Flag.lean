import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Reload
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}


def flagLog (base a : Val) : List Event :=
  [⟨base+237,5,[(.read,a,8),(.write,a,8)]⟩]

theorem flagPath (e : Entry os base s)
    (h : Held base s t (reference (input (pointers base s) (count s) s.mem.read)).keys)
    (pc : t.rip = base+237) (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (flagLog base (s.regs.rbx+344)) u ∧ Back base s u ∧ u.flags.df = false ∧
      Post (bottom s) 2144 (pointers base s) (count s) s.mem.read u.mem.read := by
  have path := single237 (s:=t) (h.stable.code e) pc h.live
  rw [h.space] at path
  let a := record (pointers base s)
  have ptr : t.regs.rbp = a := h.space
  have effect : (op237 t).mem = t.mem.writeSize .q a (t.mem.readSize .q a ||| 3) := by
    rw [← ptr];rfl
  have away (x : Val) (far : ¬within a 8 x) : (op237 t).mem.read x = t.mem.read x := by
    rw [effect]
    apply writeN_outside
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.buffers.space.bound
      omega
    exact far (inside bound hi)
  refine ⟨op237 t,path,⟨?_,h.live,?_,?_⟩,h.df,?_⟩
  · change t.rip+5 = _
    rw [pc,BitVec.add_assoc];rfl
  · change t.regs.rsp = _
    rw [sp,spot,atByte,bottom];bv_omega
  · intro x hx
    refine (away x ?_).trans (h.stable x hx)
    rcases hx with f|saved
    · exact f.2.1
    intro hit
    apply e.buffers.space.apart x ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
    rw [within,e.low]
    have := e.stackLower
    omega
  · apply finish e.buffers h.data.progress
    · rw [← wordRead,← wordRead,effect];exact read_write_word _ _ _
    · exact away

#print axioms flagPath
end Quic.InitialInstall.X86_64
