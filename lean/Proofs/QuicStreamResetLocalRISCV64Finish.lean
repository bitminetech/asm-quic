import Proofs.QuicStreamResetLocalRISCV64Scope
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}


def beforeDrop (p : Buffers) (stream : Nat) (done : Bool) :=
  decisionTrace p stream ++ (updateTrace p stream done ++ [callEvent p])

def Shape (k : Public) (es : List Event) : Prop :=
  if k.reset then es = decisionTrace k.buffers k.stream ++ returnTrace k.buffers
  else ∃ l : Load .linuxRV, ∃ c : StreamDrop.RISCV64.Invocation, ∃ trace t,
    D.publicKey c.input = dropKey .linuxRV k ∧ StreamDrop.RISCV64.Ready l c ∧
    StreamDrop.RISCV64.run l c trace (c,t) ∧
    es = beforeDrop k.buffers k.stream k.done ++ trace ++ returnTrace k.buffers

theorem shapeUnique {k : Public} {xs ys : List Event} (h : Shape k xs) (j : Shape k ys) :
    xs = ys := by
  unfold Shape at h j
  by_cases bit : k.reset = true
  · rw [if_pos bit] at h j; exact h.trans j.symm
  rw [if_neg bit] at h j
  obtain ⟨l,c,es,t,key,ready,ran,rfl⟩ := h
  obtain ⟨l',c',es',t',key',ready',ran',rfl⟩ := j
  have eq : es = es' :=
    StreamDrop.RISCV64.public_trace l c es (c,t) l' c' es' (c',t') ready ran ready' ran' (key.trans key'.symm)
  rw [eq]

structure Completed (l : Load .linuxRV) (a : Invocation) (es : List Event) (r : RAMMachine) : Prop where
  path : run l a es (a,r)
  calls : allCalls l a es r
  result : Outcome a.input.heap (origin a) (errorCode a) a.input.tx a.input.rx (current a r)
  status : reg r .x10 = 0
  register : r.regs.get? .x10 = some 0
  abi : registered.abi l a (a,r)
  memory : MemoryFrame (changed .linuxRV (buffers a)) (bytes a a.initial) (bytes a r)
  scope : ∀ event ∈ es, inScope .linuxRV (buffers a) event
  trace : Shape (publicKey a.input) es
  bound : es.length ≤ 128 + 2424 * (a.input.tx.length + a.input.rx.length)

structure EndState (l : Load .linuxRV) (a : Invocation) (s r : RAMMachine) : Prop where
  steps : Steps (buffers a).entry (returnTrace (buffers a)) s r
  pc : r.regs.get? .PC = some (continuation l)
  arenaEq : current a r = current a s
  status : reg r .x10 = 0
  register : r.regs.get? .x10 = some 0
  abi : registered.abi l a (a,r)
  memory : MemoryFrame (changed .linuxRV (buffers a)) (bytes a a.initial) (bytes a r)

theorem finish (e : Loaded l a)
    (mem : MemoryFrame (changed .linuxRV (buffers a)) (bytes a a.initial) (bytes a s))
    (rest : Restore l a s) : ∃ r, EndState l a s r := by
  obtain ⟨r,steps,ret,eq,zero,word,abi⟩ := return_zero e rest.sp rest.link rest.pc
  rw [← e.link.parent] at steps
  refine ⟨r,steps,ret,?_,zero,word,⟨ret,abi⟩,?_⟩
  · unfold current; rw [eq]
  · rw [eq]; exact mem

theorem startScope (e : Loaded l a) (done : Bool) :
    ∀ ev ∈ beforeDrop (buffers a) (origin a) done, inScope .linuxRV (buffers a) ev := by
  intro ev mem
  exact Or.inl ((List.mem_append.mp mem).elim
    (decision_scope e.geometry _ a.input.codeFit a.input.flagsFit _)
    (update_scope e.geometry _ a.input.flagsFit done _))

theorem endScope (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), inScope .linuxRV (buffers a) ev :=
  fun ev h => Or.inl (return_scope e.geometry (by rw [e.link.parent]; exact e.codeAligned.1) ev h)

theorem short (p : Buffers) (stream : Nat) (done : Bool) :
    (beforeDrop p stream done).length + (returnTrace p).length ≤ 32 := by
  cases done <;> simp [beforeDrop,decisionTrace,recordTrace,prefixTrace,updateTrace,returnTrace]

end Quic.StreamResetLocal.RISCV64
