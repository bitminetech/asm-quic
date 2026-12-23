import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Select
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


def rxReloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+116,8,[(.read,spot s 1936+128,8)]⟩,⟨base+124,8,[(.read,spot s 1936+136,8)]⟩,⟨base+132,2,[]⟩]

theorem rxReload (e : Entry os base s) (h : Held base s t done) (pc : t.rip = base+116)
    (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (rxReloadLog base s) u ∧ Held base s u done ∧
      u.rip = base+142 ∧ u.regs.rsp = spot s 1936 := by
  have code := h.stable.code e
  have p := single116 (s:=t) code pc h.live
  let v := op116 t
  have pc' : v.rip = base+124 := by change t.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single124 (s:=v) code pc' h.live
  let z := op124 v
  have pc'' : z.rip = base+132 := by change v.rip+8 = _;rw [pc',BitVec.add_assoc];rfl
  have r := single132 (s:=z) code pc'' h.live
  have addr : z.rip+2#64+8 = base+142 := by rw [pc'',BitVec.add_assoc,BitVec.add_assoc];rfl
  have valid : canonical (base+142) = true := e.codeValid 142 (by decide)
  rw [sp] at p
  rw [show v.regs.rsp = spot s 1936 from sp] at q
  rw [op132,addr,Cpu.setRipChecked,if_pos valid] at r
  exact ⟨_,p.trans (q.trans r),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,rfl,sp⟩

def txReloadLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+211,8,[(.read,spot s 1936+128,8)]⟩,⟨base+219,8,[(.read,spot s 1936+136,8)]⟩,⟨base+227,2,[]⟩]

theorem txReload (e : Entry os base s) (h : Held base s t done) (pc : t.rip = base+211)
    (sp : t.regs.rsp = spot s 1936) :
    ∃ u, Path base t (txReloadLog base s) u ∧ Held base s u done ∧
      u.rip = base+237 ∧ u.regs.rsp = spot s 1936 := by
  have code := h.stable.code e
  have p := single211 (s:=t) code pc h.live
  let v := op211 t
  have pc' : v.rip = base+219 := by change t.rip+8 = _;rw [pc,BitVec.add_assoc];rfl
  have q := single219 (s:=v) code pc' h.live
  let z := op219 v
  have pc'' : z.rip = base+227 := by change v.rip+8 = _;rw [pc',BitVec.add_assoc];rfl
  have r := single227 (s:=z) code pc'' h.live
  have addr : z.rip+2#64+8 = base+237 := by rw [pc'',BitVec.add_assoc,BitVec.add_assoc];rfl
  have valid : canonical (base+237) = true := e.codeValid 237 (by decide)
  rw [sp] at p
  rw [show v.regs.rsp = spot s 1936 from sp] at q
  rw [op227,addr,Cpu.setRipChecked,if_pos valid] at r
  exact ⟨_,p.trans (q.trans r),⟨h.data,h.live,h.df,h.stable,h.conn,h.space,h.client,h.server⟩,rfl,sp⟩
end Quic.InitialInstall.X86_64
