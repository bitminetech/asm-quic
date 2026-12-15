import Proofs.QuicStreamResetLocalX86Scope
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


def beforeDrop (p : Buffers) (stream : Nat) (done : Bool) :=
  decisionTrace p stream ++ (updateTrace p stream done ++ [callEvent p])

def Shape (os : OS) (k : Public) (es : List Event) : Prop :=
  if k.reset then es = decisionTrace k.buffers k.stream ++ returnTrace k.buffers
  else ∃ l : Load os.profile, ∃ c : StreamDrop.X86_64.Invocation os, ∃ trace t,
    D.publicKey c.input = dropKey os.profile k ∧ StreamDrop.X86_64.Ready l c ∧
    StreamDrop.X86_64.run l c trace t ∧
    es = beforeDrop k.buffers k.stream k.done ++ trace ++ returnTrace k.buffers

theorem shapeUnique {k : Public} {xs ys : List Event} (h : Shape os k xs) (j : Shape os k ys) :
    xs = ys := by
  unfold Shape at h j
  by_cases bit : k.reset = true
  · rw [if_pos bit] at h j; exact h.trans j.symm
  rw [if_neg bit] at h j
  obtain ⟨l,c,es,t,key,ready,ran,rfl⟩ := h
  obtain ⟨l',c',es',t',key',ready',ran',rfl⟩ := j
  have eq : es = es' :=
    StreamDrop.X86_64.public_trace os l c es t l' c' es' t' ready ran ready' ran' (key.trans key'.symm)
  rw [eq]

structure Completed {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : Cpu) : Prop where
  path : run l a es r
  calls : allCalls l a es r
  result : Outcome a.input.heap (origin a) (errorCode a) a.input.tx a.input.rx (current a r)
  status : r.regs.rax = 0
  abi : (registered os).abi l a r
  memory : MemoryFrame (changed os.profile (buffers a)) a.initial.mem r.mem
  scope : ∀ event ∈ es, inScope os.profile (buffers a) event
  trace : Shape os (publicKey a.input) es
  bound : es.length ≤ 128 + 2424 * (a.input.tx.length + a.input.rx.length)

structure EndState {os : OS} (l : Load os.profile) (a : Invocation os) (s r : Cpu) : Prop where
  steps : Steps (buffers a).entry (returnTrace (buffers a)) s r
  pc : r.rip = continuation l
  arenaEq : current a r = current a s
  status : r.regs.rax = 0
  abi : (registered os).abi l a r
  memory : MemoryFrame (changed os.profile (buffers a)) a.initial.mem r.mem

theorem finish (e : Loaded l a)
    (mem : MemoryFrame (changed os.profile (buffers a)) a.initial.mem s.mem)
    (rest : Restored a s) (pc : s.rip = addr (buffers a).entry 62) : ∃ r, EndState l a s r := by
  let r := returnZero (buffers a).entry s
  obtain ⟨steps,ret,eq,zero,sp,live,regs,env⟩ := return_zero e rest pc
  have finalPC := ret.trans e.returning
  have same : MemoryFrame (changed os.profile (buffers a)) a.initial.mem r.mem := by
    unfold r; rw [eq]; exact mem
  refine ⟨r,steps,finalPC,?_,zero,⟨finalPC,sp,live,regs,env⟩,same⟩
  unfold current r
  rw [eq]

theorem startScope (e : Loaded l a) (done : Bool) :
    ∀ ev ∈ beforeDrop (buffers a) (origin a) done, inScope os.profile (buffers a) ev := by
  intro ev mem
  exact Or.inl ((List.mem_append.mp mem).elim
    (decision_scope e.geometry _ a.input.codeFit a.input.flagsFit _)
    (update_scope e.geometry _ a.input.flagsFit done _))

theorem endScope (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), inScope os.profile (buffers a) ev :=
  fun ev h => Or.inl (return_scope e.geometry ev h)

theorem short (p : Buffers) (stream : Nat) (done : Bool) :
    (beforeDrop p stream done).length + (returnTrace p).length ≤ 32 := by
  cases done <;> simp [beforeDrop,decisionTrace,recordTrace,prefixTrace,updateTrace,returnTrace]

end Quic.StreamResetLocal.X86_64
