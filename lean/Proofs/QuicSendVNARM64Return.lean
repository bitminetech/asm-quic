import Proofs.QuicSendVNARM64Grant
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.Action.Registered (Completed InstructionEvent)

structure Returned (base : Address) (s t : State) : Prop where
  pc : t.pc = base+84
  live : t.status = .Running
  sp : t.sp = stack s
  header : reg t 20 = reg s 0
  size : reg t 21 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  event : reg t 23 = reg s 23
  scratch : reg t 28 = reg s 28
  node : reg t 27 = reg s 27
  status : reg t 0 = Quic.Action.status ((keyAt base s).commit 1)
  stable : Stable s t.mem

theorem actionKeeps {m n : Memory} (h : Quic.Action.ARM64.WordStores m n) : Retained m n := by
  induction h with
  | refl => exact keep _
  | write => exact store64 (keep _)
  | trans _ _ ih jh => exact Quic.StreamAdvance.ARM64.MemoryFrame.trans ih jh

theorem actionStable (e : Entry os base s) (h : Prepared base s t)
    (stores : Quic.Action.ARM64.WordStores t.mem u.mem)
    (cells : ∀ a, ¬ (keyAt base s).list.Contains a → ¬ (keyAt base s).result.Contains a →
        u.mem.cells a = t.mem.cells a) : Stable s u.mem := by
  refine ⟨Quic.StreamAdvance.ARM64.MemoryFrame.trans h.localMem.stable.keep (actionKeeps stores),?_⟩
  intro a ha
  refine (cells a ?_ ?_).trans (h.localMem.stable.frame _ ha)
  · intro inside
    have safe := (e.geometry.queue.allowedAt a inside).1
    rcases ha with ok | saved
    · have apart := ok.2.2
      change (data s).actions.toNat ≤ a.toNat ∧ a.toNat < (data s).actions.toNat + (data s).extent at inside
      unfold Outside at apart
      omega
    · have := e.room
      unfold stackFree at safe
      omega
  · intro inside
    change (stack s+128).toNat ≤ a.toNat ∧ a.toNat < (stack s+128).toNat + 8 at inside
    have bound : (stack s+128).toNat = s.sp.toNat-144+128 := slotNat e (i:=128) (by decide)
    have := e.room
    rcases ha with ok | saved
    · have sep := ok.1
      unfold stackFree at sep
      omega
    · omega

def actionTrace (base : Address) (s : State) := Quic.Action.ARM64.traceAt (keyAt base s)

theorem invoke (e : Entry os base s) (h : Prepared base s t) :
    ∃ u, Quic.Action.ARM64.Executes (actionPC base) (base+84) (actionTrace base s) t u ∧
      Returned base s u ∧ Completed (keyAt base s) 1 t.mem.read8 u.mem.read8 := by
  obtain ⟨l,call,pc,id⟩ := e.link
  have start := grant e h pc call id
  have key := atKey e h pc call
  have kind : Quic.Action.ARM64.currentKind (launch s t) = 1 := by
    change t.mem.read64 (reg t 1) = _
    rw [h.src,h.kind]
  obtain ⟨u,run,status,done,abi,stores,cells⟩ := Quic.Action.ARM64.reachedWithCells start
  rw [key,kind] at status done
  rw [pc,targetPC call,key] at run
  rw [key] at cells
  have kept : Quic.Action.ARM64.preserved t u := abi.2.2
  refine ⟨u,run,⟨abi.1.trans (targetPC call),abi.2.1,(congrArg State.sp kept.1).trans h.sp,
    ?_,?_,?_,?_,?_,status,actionStable e h stores cells⟩,done⟩
  · exact (kept.2 20 (by decide) (by decide)).trans h.header
  · exact (kept.2 21 (by decide) (by decide)).trans h.size
  · exact (kept.2 23 (by decide) (by decide)).trans h.event
  · exact (kept.2 28 (by decide) (by decide)).trans h.scratch
  · exact (kept.2 27 (by decide) (by decide)).trans h.node

#print axioms invoke
end Quic.SendVN.ARM64
