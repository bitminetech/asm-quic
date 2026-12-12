import Proofs.QuicHeapFreeX86Trace

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes)
open Quic.Put24.Contract (Load)

theorem header_unique {mem : Bytes} {extent : Nat} (heap : Heap mem extent)
    {a b : Block} (ma : a ∈ heap.blocks) (mb : b ∈ heap.blocks)
    (same : a.offset = b.offset) : a = b := by
  have fit := (heap.headers a ma).2.2.2.1
  have pos := blockBytes_pos a.order
  obtain ⟨_, _, _, unique⟩ := heap.complete a.offset (by omega)
  exact (unique a ma ⟨Nat.le_refl _, by omega⟩).trans
    (unique b mb ⟨by omega, by have pos := blockBytes_pos b.order; omega⟩).symm

private theorem freeHeader_congr {xs ys : List Block}
    (same : ∀ b, b ∈ xs ↔ b ∈ ys) (offset : Nat) :
    freeHeader xs offset = freeHeader ys offset := by
  apply Bool.eq_iff_iff.mpr
  simp only [freeHeader, List.any_eq_true]
  constructor <;> rintro ⟨b, mem, yes⟩
  · exact ⟨b, (same b).mp mem, yes⟩
  · exact ⟨b, (same b).mpr mem, yes⟩

theorem loop_topology (p : Buffers) (start : Nat) (lists : Nat → List Nat)
    {xs ys : List Block} (same : ∀ b, b ∈ xs ↔ b ∈ ys) (fuel offset order : Nat) :
    loopTrace p start xs lists fuel offset order = loopTrace p start ys lists fuel offset order := by
  induction fuel generalizing offset order with
  | zero => rfl
  | succ fuel ih =>
    simp only [loopTrace, freeHeader_congr same, List.contains_eq_mem, same, ih]

theorem coalesce_topology {m m' : Bytes} {n n' : Nat} (h : Heap m n) (h' : Heap m' n')
    (same : ∀ b, b ∈ h.blocks ↔ b ∈ h'.blocks) (fuel offset order : Nat) :
    coalesce h fuel offset order = coalesce h' fuel offset order := by
  induction fuel generalizing offset order with
  | zero => rfl
  | succ fuel ih =>
    simp only [coalesce, List.contains_eq_mem, same, ih]

def traceFor {m : Bytes} (p : Buffers) (heap : Heap (stateBytes m p) p.extent) : List Event :=
  if offsetWord m p = 0 then zeroTrace p
  else (allocatedBlock heap (offsetWord m p)).elim (zeroTrace p) (releaseTrace p heap)

theorem traceFor_zero {m : Bytes} {p : Buffers} (h : Heap (stateBytes m p) p.extent)
    (zero : offsetWord m p = 0) : traceFor p h = zeroTrace p := if_pos zero

theorem traceFor_hit {m : Bytes} {p : Buffers} (h : Heap (stateBytes m p) p.extent)
    {b : Block} (nz : offsetWord m p ≠ 0) (pick : allocatedBlock h (offsetWord m p) = some b) :
    traceFor p h = releaseTrace p h b := by
  unfold traceFor
  refine (if_neg nz).trans ?_
  exact congrArg (fun o : Option Block => o.elim (zeroTrace p) (releaseTrace p h)) pick

set_option maxHeartbeats 1200000 in
theorem traceFor_eq {m m' : Bytes} {p p' : Buffers}
    {h : Heap (stateBytes m p) p.extent} {h' : Heap (stateBytes m' p') p'.extent}
    (valid : validOffset m p h) (valid' : validOffset m' p' h')
    (same : publicKey m p h = publicKey m' p' h') : traceFor p h = traceFor p' h' := by
  have samePtr : p = p' := by
    change Public.pointers (publicKey m p h) = Public.pointers (publicKey m' p' h')
    exact @congrArg Public Buffers (publicKey m p h) (publicKey m' p' h') Public.pointers same
  have ofs : offsetWord m p = offsetWord m' p' := by
    have keyOffset := @congrArg Public Nat (publicKey m p h) (publicKey m' p' h') Public.offset same
    simpa only [publicKey] using keyOffset
  have start : h.start = h'.start := by
    change Public.heapStart (publicKey m p h) = Public.heapStart (publicKey m' p' h')
    exact @congrArg Public Nat (publicKey m p h) (publicKey m' p' h') Public.heapStart same
  have top : h.top = h'.top := by
    change Public.heapTop (publicKey m p h) = Public.heapTop (publicKey m' p' h')
    exact @congrArg Public Nat (publicKey m p h) (publicKey m' p' h') Public.heapTop same
  have lists : h.freeList = h'.freeList := by
    change Public.lists (publicKey m p h) = Public.lists (publicKey m' p' h')
    exact @congrArg Public (Nat → List Nat) (publicKey m p h) (publicKey m' p' h') Public.lists same
  have membership (b : Block) : b ∈ h.blocks ↔ b ∈ h'.blocks := by
    change (publicKey m p h).member b ↔ (publicKey m' p' h').member b
    exact Iff.of_eq (congrFun (@congrArg Public (Block → Prop) (publicKey m p h) (publicKey m' p' h') Public.member same) b)
  by_cases zero : offsetWord m p = 0
  · exact (traceFor_zero h zero).trans ((congrArg zeroTrace samePtr).trans
      (traceFor_zero h' (ofs.symm.trans zero)).symm)
  · have nz : offsetWord m' p' ≠ 0 := by rwa [← ofs]
    obtain ⟨a, pick⟩ := valid.resolve_left zero
    obtain ⟨b, pick'⟩ := valid'.resolve_left nz
    obtain ⟨ma, _, pa⟩ := allocatedBlock_spec pick
    obtain ⟨mb, _, pb⟩ := allocatedBlock_spec pick'
    have equalOffset : a.offset = b.offset := by
      simp only [payloadOffset] at pa pb
      omega
    have sameBlock := header_unique h ma ((membership b).mpr mb) equalOffset
    subst b
    apply (traceFor_hit h zero pick).trans
    apply Eq.trans _ (traceFor_hit h' nz pick').symm
    simp only [releaseTrace, samePtr, start, top, lists, loop_topology _ _ _ membership, coalesce_topology h h' membership]

structure Behavior (os : OS) (load : Load os.profile) (a : Invocation)
    (es : List Event) (t : Cpu) : Prop where
  run : (registered os).run load a es t
  abi : (registered os).returned load a t
  status : t.regs.rax = 0
  bytes : X86_64.bytes t.mem = outputBytes (X86_64.bytes a.initial.mem) (buffers load.actualEntry a) a.heap
  scope : Scoped (buffers load.actualEntry a) es
  bound : es.length ≤ 2400

theorem witness {os : OS} {load : Load os.profile} {a : Invocation} (e : LoadedEntry load a) :
    ∃ t, Behavior os load a (traceFor (m := bytes a.initial.mem) (buffers load.actualEntry a) a.heap) t := by
  let p := buffers load.actualEntry a
  let mem := bytes a.initial.mem
  by_cases zero : offsetWord mem p = 0
  · obtain ⟨t, run, abi, status, eqMem, safe⟩ := zero_execution e zero
    change ∃ t, Behavior os load a (traceFor (m := bytes a.initial.mem) p a.heap) t
    rw [traceFor_zero (p := p) (m := bytes a.initial.mem) a.heap zero]
    exact ⟨t, run, abi, status, by rw [eqMem]; exact (output_zero zero).symm, safe, by change 5 ≤ 2400; decide⟩
  · obtain ⟨b, pick⟩ := e.offset.resolve_left zero
    obtain ⟨mem, used, _⟩ := allocatedBlock_spec pick
    obtain ⟨t, run, abi, status, eqBytes⟩ := release_execution e b pick
    change ∃ t, Behavior os load a (traceFor (m := bytes a.initial.mem) p a.heap) t
    change allocatedBlock a.heap (offsetWord (bytes a.initial.mem) p) = some b at pick
    rw [traceFor_hit (p := p) (m := bytes a.initial.mem) a.heap zero pick]
    exact ⟨t, run, abi, status, eqBytes, release_scope e.leases mem used, release_length p a.heap b⟩

theorem arbitrary {os : OS} {load : Load os.profile} {a : Invocation}
    {es : List Event} {t : Cpu} (e : LoadedEntry load a) (run : (registered os).run load a es t) :
    Behavior os load a es t ∧ es = traceFor (m := bytes a.initial.mem) (buffers load.actualEntry a) a.heap := by
  obtain ⟨v, witness⟩ := witness e
  obtain ⟨trace, state⟩ := first_return_unique run.1 witness.run.1
    (run.2.trans witness.run.2.symm) (fun _ i => run.2 ▸ return_outside e i)
  exact ⟨state.symm ▸ trace.symm ▸ witness, trace⟩

theorem no_interaction {os : OS} {load : Load os.profile}
    {a : Invocation} {events : List Event} {t : Cpu}
    (run : (registered os).run load a events t) :
    (registered os).externalActions load events = [] := by
  obtain ⟨steps, ret⟩ := run
  clear ret
  generalize start : a.initial = s at steps
  clear start
  induction steps with
  | nil => rfl
  | @next first _ i _ _ site _ _ _ _ ih =>
    have member : (observe load.actualEntry i first).pc ∈ sites.map (addr load.actualEntry) :=
      List.mem_map.mpr ⟨i, site, rfl⟩
    simp only [registered] at ⊢ ih
    rw [List.filterMap_cons, if_pos member]
    exact ih

theorem implements (os : OS) : Implements (registered os) where
  status := by intro l a es t e run; exact (arbitrary e run).1.status
  byteResult := by intro l a es t e run; exact (arbitrary e run).1.bytes
  leases := by intro l a e; exact e.leases
  access := by intro l a es t e run; exact (arbitrary e run).1.scope
  abi := by intro l a es t e run; exact (arbitrary e run).1.abi
  total := by
    intro l a e
    obtain ⟨t, run⟩ := witness (os := os) e
    exact ⟨_, t, run.run⟩
  bound := by intro l a es t e run; exact (arbitrary e run).1.bound
  publicTrace := by
    intro l l' a a' es es' t t' e e' run run' key
    exact (arbitrary e run).2.trans ((traceFor_eq e.offset e'.offset key).trans (arbitrary e' run').2.symm)
  effects := by intro l a es t e run; exact no_interaction run

theorem linux_equal : LinuxExpected := baseline (implements .linux)
theorem macos_equal : MacosExpected := baseline (implements .macos)
theorem windows_equal : WindowsExpected := baseline (implements .windows)

end Quic.HeapFree.X86_64
