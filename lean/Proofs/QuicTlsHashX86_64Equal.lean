import Proofs.QuicTlsHashX86_64Saved

namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile}

def afterPop (s t : Cpu) (n : Nat) : Cpu :=
  { t with regs := {t.regs with rsp := spillAddress s (6 - n)}
           flags := Flags.add .q t.regs.rsp 40 t.flags
           rip := s.rip + BitVec.ofNat 64 (instructions link)[11+n]!.1 }

theorem post_pc (s t : Cpu) (post : ShaReturn (entered link s) t) : t.rip = s.rip + 33 :=
  post.1.trans (callee_return_slot s)

private theorem post_nonvolatile (s t : Cpu) (post : ShaReturn (entered link s) t) :
    nonvolatile t = nonvolatile s := post.2.2.2.2.1

theorem adjust {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) : Replay link base t 1 (afterPop (link := link) s t 0) := by
  have live := post.2.2.1
  have pc : t.rip = base + 33 := by rw [post_pc s t post, e.pc]
  have fetched := replay_at link base t 10 live (post_image e post) pc
  change Replay link base t 1 (step (instructions link)[10]!.2 t) at fetched
  have run : step (instructions link)[10]!.2 t = afterPop (link := link) s t 0 := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ t = _
    rw [immediate_add t .rsp 40 4 live, post_pc s t post]
    have sp : t.regs.rsp + 40#64 = spillAddress s 6 := by
      rw [post.2.1]
      change (s.regs.rsp - 96#64) + 8#64 + 40#64 = s.regs.rsp - 48#64
      rw [show 96#64 = 48#64 + 48#64 from rfl, ← BitVec.sub_sub, BitVec.add_assoc,
        show 8#64 + 40#64 = 48#64 from rfl, BitVec.sub_add_cancel]
    change ({t with
      regs := {t.regs with rsp := t.regs.rsp + 40#64}
      flags := Flags.add .q t.regs.rsp 40 t.flags
      rip := s.rip + 33 + 4#64} : Cpu) = _
    rw [sp, BitVec.add_assoc]
    rfl
  simpa only [run] using fetched

private theorem pop_instruction (n : Nat) (fit : n < 6) :
    (instructions link)[11+n]!.2 = ⟨.pop .q (.reg (spillRegister (5-n))), if n < 4 then 2 else 1⟩ ∧
    (instructions link)[11+n]!.1 + (if n < 4 then 2 else 1) = (instructions link)[11+(n+1)]!.1 := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases link <;> decide

private theorem kept_register {s t : Cpu} (post : ShaReturn (entered link s) t) (n k : Nat) (fit : k < 6) :
    (afterPop (link := link) s t n).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  have h := post_nonvolatile s t post
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (congrArg Prod.fst h)
  · exact (congrArg (fun x => x.2.1) h)
  · exact (congrArg (fun x => x.2.2.1) h)
  · exact (congrArg (fun x => x.2.2.2.1) h)
  · exact (congrArg (fun x => x.2.2.2.2.1) h)
  · exact (congrArg (fun x => x.2.2.2.2.2) h)

private theorem same_saved (s : Cpu) (k : Nat) (fit : k < 6) :
    s.setReg .q (spillRegister k) (s.regs.get (spillRegister k)) = s := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [spillRegister, Cpu.setReg, Regs.get, Regs.set, Value.writeView]

theorem pop_step {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) (n : Nat) (fit : n < 6) :
    Replay link base (afterPop (link := link) s t n) 1 (afterPop (link := link) s t (n + 1)) := by
  let i : Fin 18 := ⟨11 + n, by omega⟩
  let u := afterPop (link := link) s t n
  obtain ⟨instruction, offset⟩ := pop_instruction n fit
  have nextSP : u.regs.rsp + 8#64 = spillAddress s (6 - (n + 1)) := by
    change spillAddress s (6 - n) + 8#64 = spillAddress s (6 - (n + 1))
    rw [← show 6 - (n + 1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = s.regs.get (spillRegister (5 - n)) := by
    change t.mem.readSize .q (spillAddress s (6 - n)) = _
    rw [post_caller_word e post (by omega), ← show 5 - n + 1 = 6 - n by omega]
    exact returned_saved_word e (by omega)
  have readSame : (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.get (spillRegister (5 - n)) =
      s.regs.get (spillRegister (5 - n)) := by
    rw [← kept_register post n (5 - n) (by omega)]
    let j := 5 - n
    change (u.setReg .q .rsp (u.regs.rsp + 8#64)).regs.get (spillRegister j) = u.regs.get (spillRegister j)
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with eq | eq | eq | eq | eq | eq <;> rw [eq] <;> rfl
  have exec : step (instructions link)[i.val]!.2 u = afterPop (link := link) s t (n + 1) := by
    change step (instructions link)[11+n]!.2 _ = _
    rw [instruction, pop_effect u _ _ post.2.2.1, readValue, ← readSame, same_saved _ _ (by omega)]
    have pc : u.rip + BitVec.ofNat 64 (if n < 4 then 2 else 1) = (afterPop (link := link) s t (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 (instructions link)[11+n]!.1 + BitVec.ofNat 64 (if n < 4 then 2 else 1) =
        s.rip + BitVec.ofNat 64 (instructions link)[11+(n+1)]!.1
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextSP, pc]
    rfl
  have pc : u.rip = base + BitVec.ofNat 64 (instructions link)[i.val]!.1 := by
    change s.rip + _ = base + _
    rw [e.pc]
  simpa only [exec] using replay_at link base u i post.2.2.1 (show memoryBytes u.mem base (image link).length = image link from post_image e (t := t) post) pc

private theorem pops {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) (n : Nat) (fit : n ≤ 6) :
    Replay link base (afterPop (link := link) s t 0) n (afterPop (link := link) s t n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).trans (pop_step e post n (by omega))

def finished (s t : Cpu) : Cpu :=
  ((afterPop (link := link) s t 6).setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s)

theorem returned {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) : Replay link base (afterPop (link := link) s t 6) 1 (finished (link := link) s t) := by
  let u := afterPop (link := link) s t 6
  have stack : u.regs.rsp = s.regs.rsp := BitVec.sub_zero _
  have ret : continuation u = continuation s := by
    change t.mem.readSize .q (spillAddress s 0) = _
    rw [post_caller_word e post (by decide), show spillAddress s 0 = s.regs.rsp from stack, caller_return_slot e]
  have exec : step (instructions link)[17]!.2 u = finished (link := link) s t := by
    change step ⟨.ret, 1⟩ u = _
    have checked : canonical (continuation u) = true := (congrArg canonical ret).trans e.returnCanonical
    rw [return_effect u post.2.2.1 checked, stack, ret]
    rfl
  have pc : u.rip = base + 47 := by
    change s.rip + 47 = base + 47
    rw [e.pc]
  have fetched := replay_at link base u 17 post.2.2.1 (show memoryBytes u.mem base (image link).length = image link from post_image e (t := t) post) pc
  change Replay link base u 1 (step (instructions link)[17]!.2 u) at fetched
  simpa only [exec] using fetched

theorem outcome_from_post (run : Cpu → Cpu → Prop) {base : Val} {s : Cpu}
    (e : EntryConditions link base s)
    (resume : ∃ t, run (entered link s) t ∧ ShaReturn (entered link s) t) :
    CallerOutcome link base run s := by
  obtain ⟨t, call, post⟩ := resume
  have h := ((adjust e post).trans (pops e post 6 (by decide))).trans (returned e post)
  refine ⟨entered link s, t, finished (link := link) s t, replay_to_callee e, call, h, rfl, rfl, post.2.2.1,
    post.2.2.2.1, post_nonvolatile s t post, ?_, ?_⟩
  · have digestPost := post.2.2.2.2.2.1
    change memoryBytes t.mem (s.regs.rdi + 616) 32 = (digest (entered link s).mem (s.regs.rdi + 704)).toList at digestPost
    rw [digest_before_callee e] at digestPost
    exact digestPost
  · intro a qsep ssep
    have lower := e.stackLower
    change t.mem.read a = s.mem.read a
    rw [post_frame_read e post qsep (by unfold outside at *; omega)]
    apply call_memory_outside e
    unfold outside at *
    omega

theorem equal : EqualExpected := by
  intro run link base s e contract
  have tc : (entered link s).rip = target link base := by
    change target link s.rip = target link base
    rw [e.pc]
  exact outcome_from_post run e (contract (entered link s) tc (entered_layout e))

#print axioms equal
end Quic.TlsHash.X86_64
