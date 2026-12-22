import Proofs.QuicDeriveSecretX86Prefix
import Expected.QuicDeriveSecretX86Outcome
import Proofs.QuicDeriveSecretX86Restore
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

def setupLog (base sp : Val) : List Event :=
  [⟨base+37,3,[]⟩,⟨base+40,3,[]⟩,⟨base+43,4,[(.read,sp-88,8)]⟩,
   ⟨base+47,7,[]⟩,⟨base+54,6,[]⟩,⟨base+60,6,[]⟩,⟨base+66,5,[(.read,sp-88+8,8)]⟩,
   ⟨base+71,5,[(.write,sp-88-8,8)]⟩]

structure Ready (base : Val) (s t u : Cpu) : Prop where
  pc : u.rip = expandPC base
  live : u.ms = none
  df : u.flags.df = false
  sp : u.regs.rsp = spillAddress s 12
  args : Quic.ExpandLabel.X86_64.pointers u = expandArgs (pointers s)
  mem : u.mem = t.mem.writeSize .q (spillAddress s 12) (base+76)

theorem setup (e : Entry link base s) (g : Grants os base s) (h : Resumed base s t) :
    ∃ u, Path base t (setupLog base s.regs.rsp) u ∧ Ready base s t u := by
  have code : readsImage t.mem.read base x86Image := by
    apply imageKept e
    intro a sep other
    apply h.frame a sep
    rintro ⟨i,hi,rfl⟩
    unfold tlsFree outside at other
    rw [tlsNat e (by omega)] at other
    omega
  have can : canonical (expandPC base) = true := by
    have v := (g.loaded t.mem h.frame).codeValid 0 (by decide)
    simpa [atByte] using v
  let v37 := t
  have pc37 := h.pc
  have p37 := single37 (s:=v37) code pc37 h.running
  let v40 := op37 v37
  have pc40 : v40.rip = base+40 := by
    change v37.rip+3 = _
    rw [show v37.rip = base+37 from pc37,BitVec.add_assoc];rfl
  have p40 := single40 (s:=v40) code pc40 h.running
  let v43 := op40 v40
  have pc43 : v43.rip = base+43 := by
    change v40.rip+3 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p43 := single43 (s:=v43) code pc43 h.running
  let v47 := op43 v43
  have pc47 : v47.rip = base+47 := by
    change v43.rip+4 = _
    rw [pc43,BitVec.add_assoc];rfl
  have p47 := single47 (s:=v47) code pc47 h.running
  let v54 := op47 v47
  have pc54 : v54.rip = base+54 := by
    change v47.rip+7 = _
    rw [pc47,BitVec.add_assoc];rfl
  have p54 := single54 (s:=v54) code pc54 h.running
  let v60 := op54 v54
  have pc60 : v60.rip = base+60 := by
    change v54.rip+6 = _
    rw [pc54,BitVec.add_assoc];rfl
  have p60 := single60 (s:=v60) code pc60 h.running
  let v66 := op60 v60
  have pc66 : v66.rip = base+66 := by
    change v60.rip+6 = _
    rw [pc60,BitVec.add_assoc];rfl
  have p66 := single66 (s:=v66) code pc66 h.running
  let v71 := op66 v66
  have pc71 : v71.rip = base+71 := by
    change v66.rip+5 = _
    rw [pc66,BitVec.add_assoc];rfl
  have sp : v71.regs.rsp - 8 = spillAddress s 12 := by
    change t.regs.rsp - 8 = _
    rw [h.sp,BitVec.sub_sub];rfl
  let last := {v71 with regs := {v71.regs with rsp := spillAddress s 12}, rip := expandPC base, mem := t.mem.writeSize .q (spillAddress s 12) (base+76)}
  have call : step ⟨.call (.rel (-17916)),5⟩ v71 = last := by
    have resume : v71.rip + 5#64 = base + 76 := by rw [pc71,BitVec.add_assoc];rfl
    rw [call_effect v71 (-17916) h.running (by rw [resume];exact can),resume]
    change {v71 with regs := {v71.regs with rsp := v71.regs.rsp - 8}, rip := expandPC base, mem := t.mem.writeSize .q (v71.regs.rsp - 8) (base+76)} = _
    rw [sp]
  have p71 := one (s:=v71) (off:=71) code (by decide +kernel) pc71 h.running dec71 call
  unfold observe at p71
  rw [pc71,show v71.regs.rsp = s.regs.rsp-88 from h.sp] at p71
  rw [show v43.regs.rsp = s.regs.rsp-88 from h.sp] at p43
  rw [show v66.regs.rsp = s.regs.rsp-88 from h.sp] at p66
  refine ⟨last,p37.trans (p40.trans (p43.trans (p47.trans (p54.trans (p60.trans (p66.trans p71)))))),
    rfl,h.running,h.forward,rfl,?_,rfl⟩
  have dst : t.regs.rsp+8 = spillAddress s 10 := by
    rw [h.sp]
    change s.regs.rsp-88+8 = s.regs.rsp-80
    bv_omega
  change Quic.ExpandLabel.Args.mk t.regs.r12 t.regs.r13 (t.mem.readSize .q t.regs.rsp)
    (tls t+616) 32 32 (t.mem.readSize .q (t.regs.rsp+8)) = _
  rw [h.secret,h.label,dst,h.sp,h.bp,h.dst,show s.regs.rsp-88 = spillAddress s 11 from rfl,h.length]
  rfl

end Quic.DeriveSecret.X86_64
