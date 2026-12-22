import Proofs.QuicInitialDeriveX86CID

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def cidArgsLog (base : Val) : List Event :=
  [⟨base+164,5,[]⟩,⟨base+169,4,[]⟩,⟨base+173,3,[]⟩]

theorem cidArgs (e : Entry os base s) (h : At base s t 164) :
    ∃ u, Path base t (cidArgsLog base) u ∧
      Aligned base s u (s.regs.rsi+8) 176 1640 (count s) ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have pc164 : t.rip = base+164 := h.pc
  have p164 := single164 (s:=t) code pc164 h.live
  let z169 := op164 t
  have pc169 : z169.rip = base+169 := by
    change t.rip+5 = _
    rw [pc164,BitVec.add_assoc];rfl
  have p169 := single169 (s:=z169) code pc169 h.live
  let z173 := op169 z169
  have pc173 : z173.rip = base+173 := by
    change z169.rip+4 = _
    rw [pc169,BitVec.add_assoc];rfl
  have p173 := single173 (s:=z173) code pc173 h.live
  let z176 := op173 z173
  have pc176 : z176.rip = base+176 := by
    change z173.rip+3 = _
    rw [pc173,BitVec.add_assoc];rfl
  refine ⟨z176,p164.trans (p169.trans p173),⟨⟨pc176,h.live,h.df,h.sp,h.size,h.dst,h.cid,h.fixed⟩,?_,?_,?_⟩,rfl⟩
  · change t.regs.rbx+8 = _
    rw [h.cid]
  · change t.regs.rsp+104 = _
    rw [h.sp];exact plus _ 1536 104
  · change t.regs.r12 = _
    rw [h.size,count,BitVec.ofNat_toNat]
    simp

variable {z0 : Cpu}

def beforeCID (base : Val) (s : Cpu) :=
  saltReloadLog base s ++ (cidHeaderLog base s ++ (cidArgsLog base ++ (cidAlignLog base ++ cidStoreLog base s)))

theorem cidCall (e : Entry os base s) (r : CopyCode base s) (atSalt : At base s z0 115)
    (salt0 : Staged (z0.mem.readSize .q) z0.mem.read (spot s 1568) salt) :
    ∃ t u, Path base z0 (beforeCID base s) t ∧
      Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s (s.regs.rsi+8) 1640 (count s)) t u ∧
      At base s u 220 ∧ Staged (u.mem.readSize .q) u.mem.read (spot s 1568) salt ∧
      Staged (u.mem.readSize .q) u.mem.read (spot s 1616) (input (pointers base s) (count s) s.mem.read) := by
  obtain ⟨v0,back,av,mv⟩ := saltReload e atSalt
  rw [← mv] at salt0
  obtain ⟨a,path,ha,sa,header⟩ := cidHeader e av salt0
  have al : (s.regs.rsi+8).toNat%8 = 0 := by
    have mod := e.cidAligned
    rw [BitVec.toNat_add]
    change ((s.regs.rsi).toNat+8)%(2^64)%8 = 0
    omega
  have size := e.length
  obtain ⟨b,p,hb,mb⟩ := cidArgs e ha
  obtain ⟨c,q,hc,mc⟩ := cidAlign hb e ⟨e.stack.mod8 (by decide) (by decide),al⟩
  obtain ⟨t,z,h,kept⟩ := hc.cidPush e r.target
  obtain ⟨u,call,atU,d,bytes⟩ := h.run e r (e.buffers.id size) al (by decide) (by omega) (by decide) (by decide)
  rw [mc,mb] at kept
  have hd := kept.header (by decide) (by decide) header
  have st := kept.salt sa
  refine ⟨t,u,back.trans (path.trans (p.trans (q.trans z))),call,atU,
    saltKept e d (by decide) (by omega) st,Staged.fromCopy
    (headerKept e d (by decide) (by decide) (.inr (by decide)) hd) ?_ (show Quic.ExpandLabel.collect s.mem.read (s.regs.rsi+8) (count s) = _ from rfl)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (spot s 1616) 24 = spot s 1640 from plus _ _ _]
  exact bytes j hj

#print axioms cidCall
end Quic.InitialDerive.X86_64
