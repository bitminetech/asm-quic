import Proofs.QuicOnFinX86Test
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


def cached (s t : Cpu) : Prop :=
  t.regs.rbx = s.mem.readSize .q (s.regs.rbp+616) ∧
  t.regs.r13 = s.mem.readSize .q (s.regs.rbp+624) ∧
  t.regs.r14 = s.mem.readSize .q (s.regs.rbp+632) ∧
  t.regs.r15 = s.mem.readSize .q (s.regs.rbp+640)

structure Launch (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = macPC base
  live : t.ms = none
  forward : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-176
  wire : t.regs.r12 = s.regs.rdi
  secret : t.regs.rdi = s.regs.rdx
  output : t.regs.rsi = s.regs.rsp-136
  tls : t.regs.rbp = s.regs.rbp
  link : t.mem.readSize .q t.regs.rsp = base+74
  stable : Stable s t.mem
  data : Quic.FinishedMac.Outside (bottom s) 2000 s.mem.read t.mem.read
  saved : cached s t

theorem readCache (e : Entry os base s) (hi : i+8 ≤ 8168) :
    (spills s 6).readSize .q (atByte s.regs.rbp i) = s.mem.readSize .q (atByte s.regs.rbp i) := by
  apply read_word_unchanged
  intro j hj
  change (spills s 6).read (atByte (atByte s.regs.rbp i) j) = s.mem.read (atByte (atByte s.regs.rbp i) j)
  rw [plus]
  apply prologueAway e 6 (by decide)
  have h : ¬within (bottom s) 2000 (atByte s.regs.rbp (i+j)) := e.buffers.tls.away (by omega)
  rw [within,e.low] at h
  unfold outside
  omega

def front (base : Val) (s : Cpu) := testLog base s.regs.rsp ++
  [⟨base+33,7,[(.read,s.regs.rbp+616,8)]⟩,⟨base+40,7,[(.read,s.regs.rbp+624,8)]⟩,
   ⟨base+47,7,[(.read,s.regs.rbp+632,8)]⟩,⟨base+54,7,[(.read,s.regs.rbp+640,8)]⟩,
   ⟨base+61,3,[]⟩,⟨base+64,5,[]⟩,⟨base+69,5,[(.write,s.regs.rsp-168-8,8)]⟩]

theorem start (e : Entry os base s) (ok : length (pointers base s) = 32) :
    ∃ t, Path base s (front base s) t ∧ Launch base s t := by
  have path := test e
  rw [if_pos ok] at path
  have code := prologueImage e 6 (by decide)
  let t33 := tested base s 33
  have pc33 : t33.rip = base+33 := rfl
  have sp : t33.regs.rsp = s.regs.rsp-168 := by
    change s.regs.rsp-48-120 = _
    rw [BitVec.sub_sub];rfl
  have p33 := single33 (s:=t33) code pc33 e.running
  let t40 := op33 t33
  have pc40 : t40.rip = base+40 := by
    change t33.rip+7 = _
    rw [pc33,BitVec.add_assoc];rfl
  have p40 := single40 (s:=t40) code pc40 e.running
  let t47 := op40 t40
  have pc47 : t47.rip = base+47 := by
    change t40.rip+7 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p47 := single47 (s:=t47) code pc47 e.running
  let t54 := op47 t47
  have pc54 : t54.rip = base+54 := by
    change t47.rip+7 = _
    rw [pc47,BitVec.add_assoc];rfl
  have p54 := single54 (s:=t54) code pc54 e.running
  let t61 := op54 t54
  have pc61 : t61.rip = base+61 := by
    change t54.rip+7 = _
    rw [pc54,BitVec.add_assoc];rfl
  have p61 := single61 (s:=t61) code pc61 e.running
  let t64 := op61 t61
  have pc64 : t64.rip = base+64 := by
    change t61.rip+3 = _
    rw [pc61,BitVec.add_assoc];rfl
  have p64 := single64 (s:=t64) code pc64 e.running
  let t69 := op64 t64
  have pc69 : t69.rip = base+69 := by
    change t64.rip+5 = _
    rw [pc64,BitVec.add_assoc];rfl
  have call := call69 (s:=s) (t:=t69) code pc69 e.running sp e.target
  refine ⟨_,path.trans (p33.trans (p40.trans (p47.trans (p54.trans (p61.trans (p64.trans call)))))),
    rfl,e.running,e.forward,rfl,rfl,rfl,?_,rfl,?_,pushedStable e (fun _ _ => rfl),before e,?_⟩
  · change t33.regs.rsp+32 = _
    rw [sp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · exact read_write_word (spills s 6) (s.regs.rsp-176) (base+74)
  · exact ⟨readCache e (i:=616) (by decide),readCache e (i:=624) (by decide),
      readCache e (i:=632) (by decide),readCache e (i:=640) (by decide)⟩

#print axioms start
end Quic.OnFin.X86_64
