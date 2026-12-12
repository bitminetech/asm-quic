import Proofs.QuicCryptoUnackedX86Offset
import Proofs.QuicCryptoUnackedX86FrameHead
import Proofs.QuicCryptoUnackedX86FrameTail

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def frameTrace (base : Address) (b : Layout) (j i : Nat) (crypto : Bool) : List Access :=
  frameHeadTrace base ++ [readAt base 25 3 (framePtr b j i) 1, idle base 26 2] ++
    (if crypto then offsetTrace base b j i else []) ++ frameTailTrace base

def framesTrace (base : Address) (b : Layout) (j : Nat) :
    Nat → List Bool → List Access
  | _, [] => frameHeadTrace base
  | i, crypto :: rest => frameTrace base b j i crypto ++ framesTrace base b j (i+1) rest

abbrev frameTouched : List GPR := [.rax, .r9, .rcx, .rbx]

theorem keepMore {a t : Cpu} {xs ys : List GPR} (keep : Kept a t xs)
    (more : ∀ r ∈ xs, r ∈ ys) : Kept a t ys :=
  fun r no => keep r (fun old => no (more r old))

theorem keptCompose {a b c : Cpu} {L : List GPR} (ab : Kept a b L) (bc : Kept b c L) :
    Kept a c L := fun r n => (bc r n).trans (ab r n)

theorem offsetChoice {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 27) (mem : a.mem = savedMemory s.machine)
    {j i : Nat} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (idx : i < (s.layout.record s.slots j).frames.length)
    (ptr : a.regs.rbx = framePtr s.layout j i) {best : UInt64}
    (current : a.regs.r9 = best.toBitVec)
    (kind : ((s.layout.record s.slots j).frames[i]).kind = 1) :
    ∃ t, Walk l.actualEntry (returnPC l) (offsetTrace l.actualEntry s.layout j i) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 32 ∧ t.mem = a.mem ∧
      t.regs.r9 = (frameMin best ((s.layout.record s.slots j).frames[i])).toBitVec ∧
      Kept a t [.rax, .r9] ∧ controlled a t := by
  obtain ⟨b, wb, rb, pb, mb, cand, kb, cb⟩ := loadOffset h ready here mem row live space idx ptr kind
  have held : b.regs.r9 = best.toBitVec := (kb .r9 (by simp)).trans current
  obtain ⟨t, wt, rt, pt, mt, result, kt, ct⟩ := chooseOffset rb pb cand held
  refine ⟨t, wb.append wt, rt, pt, mt.trans mb, ?_, ?_, controlledTrans cb ct⟩
  · simpa [frameMin, kind] using result
  · exact keptCompose (keepMore kb (by simp)) (keepMore kt (by simp))

theorem frameStep {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 23) (mem : a.mem = savedMemory s.machine)
    {j i n : Nat} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (idx : i < (s.layout.record s.slots j).frames.length)
    (limit : n < 6) (count : a.regs.rcx = .ofNat 64 (n+1))
    (ptr : a.regs.rbx = framePtr s.layout j i) {best : UInt64}
    (current : a.regs.r9 = best.toBitVec) :
    let f := (s.layout.record s.slots j).frames[i]
    ∃ t, Walk l.actualEntry (returnPC l) (frameTrace l.actualEntry s.layout j i (f.kind == 1)) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 23 ∧ t.mem = a.mem ∧
      t.regs.r9 = (frameMin best f).toBitVec ∧
      t.regs.rcx = .ofNat 64 n ∧ t.regs.rbx = framePtr s.layout j (i+1) ∧
      Kept a t frameTouched ∧ controlled a t := by
  let b := s.layout
  let f := (b.record s.slots j).frames[i]
  let base := l.actualEntry
  let stop := returnPC l
  obtain ⟨m, wm, rm, pm, mm, am, fm⟩ := frameGuard h ready here (by omega) count
  have lim := h.wellFormed.frameLimit j row live space
  have fp : fits b.stateRegion (framePtr b j i) 1 := by
    apply fit_slot h.wellFormed row (by decide)
    change 24 + 16 * i + 1 ≤ 128
    omega
  have mp : m.regs.rbx = framePtr b j i := by rwa [am]
  have pm' : m.rip = site base 25 := by simpa [base] using pm
  obtain ⟨r, wr, rr, pr, mr, ar, fr⟩ :=
    frameKind h rm pm' (mm.trans mem) mp fp (h.layout.kind j row live space i idx)
  have rg : r.regs = a.regs := ar.trans am
  have main : ∃ u, Walk base stop (if f.kind == 1 then offsetTrace base b j i else []) r u ∧
      Ready base stop u ∧ u.rip = site base 32 ∧ u.mem = r.mem ∧
      u.regs.r9 = (frameMin best f).toBitVec ∧
      u.regs.rcx = .ofNat 64 (n+1) ∧ u.regs.rbx = framePtr b j i ∧
      Kept r u frameTouched ∧ controlled r u := by
    by_cases crypto : f.kind = 1
    · have at27 : r.rip = site base 27 := by simpa [f, b, base, crypto] using pr
      have rp : r.regs.rbx = framePtr b j i := by rwa [rg]
      have rb : r.regs.r9 = best.toBitVec := rg ▸ current
      obtain ⟨u, wu, ru, pu, mu, result, ku, fu⟩ :=
        offsetChoice h rr at27 (mr.trans (mm.trans mem)) row live space idx rp rb crypto
      -- Loading the packed offset and comparing it use only RAX and R9.
      have regs : u.regs.rcx = r.regs.rcx ∧ u.regs.rbx = r.regs.rbx :=
        ⟨ku .rcx (by simp), ku .rbx (by simp)⟩
      exact ⟨u, by simpa [crypto] using wu, ru, pu, mu, result,
         regs.1.trans (rg ▸ count), regs.2.trans rp, keepMore ku (by simp [frameTouched]), fu⟩
    · have at32 : r.rip = site base 32 := by simpa [f, b, base, crypto] using pr
      have rbest : r.regs.r9 = (frameMin best f).toBitVec := by
        simp [frameMin, crypto, rg, current]
      refine ⟨r, ?_, rr, at32, rfl, rbest, rg ▸ count, rg ▸ ptr, fun _ _ => rfl, controlledRefl _⟩
      simp [crypto, Walk.nil]
  obtain ⟨u, wu, ru, pu, mu, bu, nu, su, ku, cu⟩ := main
  obtain ⟨t, wt, rt, pt, mt, nt, st, kt, ct⟩ := frameAdvance h ru pu limit nu
  have bt : t.regs.r9 = (frameMin best f).toBitVec := (kt .r9 (by simp)).trans bu
  have px : t.regs.rbx = framePtr b j (i+1) := by
    rw [st, su]
    unfold framePtr frameOffset
    rw [address_add]
    congr 1
  refine ⟨t, ?_, rt, pt, mt.trans (mu.trans (mr.trans mm)), bt, nt, px, ?_,
    controlledTrans (controlledTrans fm fr) (controlledTrans cu ct)⟩
  · simpa [frameTrace, List.append_assoc, b, f, base] using wm.append (wr.append (wu.append wt))
  · exact keptCompose (by intro r hr; rw [rg])
      (keptCompose ku (keepMore kt (by simp)))


theorem scanFrames {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    {j : Nat} (row : j < s.layout.count)
    (live : (s.layout.record s.slots j).live = true)
    (space : (s.layout.record s.slots j).space = s.layout.space)
    (rest : List Frame) {i : Nat} (index : (s.layout.record s.slots j).frames.drop i = rest)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry 23) (mem : a.mem = savedMemory s.machine)
    (count : a.regs.rcx = .ofNat 64 rest.length)
    (ptr : a.regs.rbx = framePtr s.layout j i) {best : UInt64}
    (current : a.regs.r9 = best.toBitVec) :
    ∃ t, Walk l.actualEntry (returnPC l)
      (framesTrace l.actualEntry s.layout j i (rest.map fun f => f.kind == 1)) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 35 ∧ t.mem = a.mem ∧
      t.regs.r9 = (rest.foldl frameMin best).toBitVec ∧ Kept a t frameTouched ∧ controlled a t := by
  induction rest generalizing i a best with
  | nil =>
    obtain ⟨t, wt, rt, pt, mt, regs, ct⟩ := frameGuard h ready here (n := 0) (by decide) count
    exact ⟨t, wt, rt, pt, mt, regs ▸ current, fun r _ => by rw [regs], ct⟩
  | cons f rest ih =>
    have len := congrArg List.length index
    rw [List.length_drop, List.length_cons] at len
    have idx : i < (s.layout.record s.slots j).frames.length := by omega
    have limit := h.wellFormed.frameLimit j row live space
    have n : rest.length < 6 := by omega
    rw [List.drop_eq_getElem_cons idx] at index
    obtain ⟨rfl, tail⟩ := List.cons.inj index
    have count' : a.regs.rcx = .ofNat 64 (rest.length + 1) := count
    obtain ⟨m, wm, rm, pm, mm, bm, cm, pm', km, fm⟩ :=
      frameStep h ready here mem row live space idx n count' ptr current
    obtain ⟨t, wt, rt, pt, mt, bt, kt, ft⟩ :=
      ih tail rm pm (mm.trans mem) cm pm' bm
    exact ⟨t, wm.append wt, rt, pt, mt.trans mm, bt, keptCompose km kt, controlledTrans fm ft⟩

end Quic.CryptoUnacked.X86_64
