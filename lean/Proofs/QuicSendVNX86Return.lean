import Proofs.QuicSendVNX86Grant
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

open Quic.Action.Registered (Completed InstructionEvent)

structure Returned (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+74
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-136
  bp : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  status : t.regs.rax = Quic.Action.status ((keyAt base s).commit 1)
  stable : Stable s t.mem

theorem actionStable (e : Entry os base s) (h : Prepared base s t)
    (done : Completed (keyAt base s) 1 t.mem.read u.mem.read) : Stable s u.mem := by
  intro a ha
  refine (done.2.2 a ?_ ?_).trans (h.localMem.stable _ ha)
  · intro inside
    have safe := (e.geometry.queue.allowedAt a inside).1
    rcases ha with ok | saved
    · have apart := ok.2.2
      change (data s).actions.toNat ≤ a.toNat ∧ a.toNat < (data s).actions.toNat + (data s).extent at inside
      unfold Outside at apart
      omega
    · have := e.stackLower
      unfold stackFree outside at safe
      omega
  · intro inside
    change (spillAddress s 9).toNat ≤ a.toNat ∧ a.toNat < (spillAddress s 9).toNat + 8 at inside
    rw [slotNat e (by decide)] at inside
    have := e.stackLower
    rcases ha with ok | saved
    · have sep := ok.1
      unfold stackFree outside at sep
      omega
    · omega

def actionTrace (base : Val) (s : Cpu) := Quic.Action.X86_64.traceAt (keyAt base s)

theorem invoke (e : Entry os base s) (h : Prepared base s t) :
    ∃ u, Quic.Action.X86_64.Executes (actionPC base) (base+74) (launch s t) (actionTrace base s) t u ∧
      Returned base s u ∧ Completed (keyAt base s) 1 t.mem.read u.mem.read := by
  obtain ⟨l,call,pc,id⟩ := e.link
  have start := grant e h pc call id
  have key := atKey e h pc call
  have kind : Quic.Action.X86_64.kind (launch s t).cpu = 1 := by
    change t.mem.readSize .q t.regs.rsi = _
    rw [h.src,h.kind]
  obtain ⟨u,run,status,done,abi,_⟩ := Quic.Action.X86_64.reached start
  rw [key,kind] at status done
  rw [pc,targetPC call,key] at run
  have kept : Quic.Action.X86_64.preserved t u := abi.2.2.2
  have sp : u.regs.rsp = s.regs.rsp-136 := by
    have ret : u.regs.rsp = Quic.Action.Registered.address t.regs.rsp 8 := abi.2.2.1
    rw [ret,h.sp];unfold Quic.Action.Registered.address spillAddress;bv_omega
  refine ⟨u,run,⟨abi.1.trans (targetPC call),abi.2.1,kept.2.trans h.df,sp,
    ?_,?_,?_,?_,?_,status,actionStable e h done⟩,done⟩
  · exact (congrArg (fun z => z.regs.rbp) kept.1).trans h.bp
  · exact (congrArg (fun z => z.regs.r12) kept.1).trans h.event
  · exact (congrArg (fun z => z.regs.r13) kept.1).trans h.size
  · exact (congrArg (fun z => z.regs.r14) kept.1).trans h.scratch
  · exact (congrArg (fun z => z.regs.r15) kept.1).trans h.node

#print axioms invoke
end Quic.SendVN.X86_64
