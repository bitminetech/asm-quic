import Proofs.QuicShellReceiveRISCV64Possible
import Proofs.QuicShellReceiveRegions

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellReceive.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellReceive (Input Datagram)
open Quic.ShellSockaddr.RISCV64 (read)
variable {w : Input} {past : Prefix} {off i : Nat} {fd : Word}
set_option linter.unusedSimpArgs false

def tailArea (c : Layout) (p : Key) (off : Nat) (x : Address) :=
  (∃ j, 112 ≤ j ∧ j < 160 ∧ x = plus c.stack j) ∨
  (∃ j, off ≤ j ∧ j < p.extent ∧ x = plus (c.physical p.list) j)

theorem tailSafe (e : Loaded c l p s) (room : off+2112 ≤ p.extent)
    {q : ShellReceive.Request} {x : Address}
    (hit : physicalWrites c p (.recvfrom k off q) x) : tailArea c p off x := by
  obtain ⟨v,vs,rfl⟩ := hit
  change osWrites .linuxRV p off v at vs
  rcases vs with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · right
    refine ⟨off+64+j,by omega,by omega,?_⟩
    rw [show plus p.list off+64 = plus p.list (off+64) from plus_add _ _ 64,
      plus_add,e.native.linear _ (by omega)]
  · left
    refine ⟨112+j,by omega,by omega,?_⟩
    change c.physical (plus (p.frame .receive .linuxRV) 112 + BitVec.ofNat 64 j) = _
    rw [plus_add,e.native.stackMap _ (by omega)]
  · left
    refine ⟨144+j,by omega,by omega,?_⟩
    change c.physical (plus (p.frame .receive .linuxRV) 144 + BitVec.ofNat 64 j) = _
    rw [plus_add,e.native.stackMap _ (by omega)]

theorem tailBroad (e : Loaded c l p s) {x : Address} (h : tailArea c p off x) :
    c.changed p x := by
  rcases h with ⟨j,_,hj,rfl⟩ | ⟨j,_,hj,rfl⟩
  · left
    have mem := offset_in e.stackValid (inside_offset e.stackValid (d := 0) (w := 160)
      (by change 0+160 ≤ 160;decide) (by decide)) hj
    simpa [Layout.frame,plus] using mem
  · right
    rw [← e.native.linear _ hj]
    exact eventByte e hj

def Frame (c : Layout) (p : Key) (off : Nat) (t u : RAMMachine) :=
  ∀ i, (∀ x, tailArea c p off x → i ≠ x.toNat) → u.mem[i]? = t.mem[i]?

theorem tailJournal (e : Loaded c l p s)
    (h : Journal p w past off ((model c).reader s) ((model c).reader t))
    (fr : Frame c p off t u) :
    Journal p w past off ((model c).reader s) ((model c).reader u) := by
  have high := h.high
  have low := h.minimum
  have bytes (j : Nat) (hj : j < off) :
      read u (c.physical (plus p.list j)) = read t (c.physical (plus p.list j)) := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [fr _ ?_]
    intro x hit eq
    have apart := e.native.apart _ (eventByte e (i := j) (by omega))
    have same := BitVec.eq_of_toNat_eq eq
    subst x
    rcases hit with ⟨k,lo,hi,atK⟩ | ⟨k,lo,hi,atK⟩
    · apply apart
      rw [atK]
      have bound := offset_in e.stackValid (inside_offset e.stackValid (d := 0) (w := 160)
        (by change 0+160 ≤ 160;decide) (by decide)) hi
      simpa [Layout.frame,plus] using bound
    · rw [e.native.linear _ (by omega)] at atK
      have lim := e.geometry.endPtr
      have := plusInj _ (by omega) (by omega) atK
      omega
  exact h.keep ⟨fun j _ hj _ => congrArg some (wordPreserved e (i := j) (by omega)
    (fun k _ _ => bytes k (by omega))),fun j _ hj => bytes j hj⟩
    (congrArg some (wordPreserved e (i := 16) (by omega) (fun k _ _ => bytes k (by omega))))

theorem Saved.tail (e : Loaded c l p s) (h : Saved c p s t 13)
    (fr : Frame c p off t u) (controls : ∀ r ∉ mutableRegs, u.regs.get? r = s.regs.get? r)
    (retains : RetainsRAM t u) : Saved c p s u 13 := by
  refine ⟨⟨controls,?_,h.stable.resident.trans retains⟩,?_,?_⟩
  · intro j protectedByte
    rw [fr _ ?_]
    · exact h.stable.protectedBytes j protectedByte
    intro x hit eq
    have no : ¬ c.protectedRAM x.toNat :=
      (tailBroad e hit).elim (e.stackSafe _) (e.native.writable _)
    exact no (eq ▸ protectedByte)
  · intro j hj k hk
    rw [fr _ ?_]
    · exact h.saved j hj k hk
    intro x hit eq
    have mem := stackByte e j hj k hk
    have same := BitVec.eq_of_toNat_eq eq
    subst x
    rcases hit with ⟨d,lo,hi,atD⟩ | ⟨d,lo,hi,atD⟩
    · unfold phys at atD
      have same : plus c.stack (8*j+k) = plus c.stack d := (plus_add _ _ _).symm.trans atD
      have := plusInj _ (by omega) (by omega) same
      omega
    · have event := eventByte e hi
      rw [e.native.linear _ hi,← atD] at event
      exact e.native.apart _ event mem
  · intro x away
    rw [fr _ ?_]
    · exact h.frame x away
    intro y hit eq
    apply away
    rw [BitVec.eq_of_toNat_eq eq]
    exact tailBroad e hit

theorem provider_linux (e : Loaded c l p s)
    (h : Prepared c p s w past i off fd (.recvfrom k off (ShellReceive.request .linux fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .linux fd)
    Block (model c) p u env q (providerPlan p q .linuxRV) (Responded c p s w past i off fd (env k)) := by
  intro q cs ys post tail
  refine Executes.invoke (eng := engine c p env) (ev := some ⟨plus p.entry 114,4,[]⟩)
    (port := .kernel) (xs := ys) (localPC e (by decide) h.pc)
    (syscall e h.stable h.pc (by decide)) h.ready (possible e h.room u h.pc k fd) ?_
  intro t answer
  change Reply c p env (.recvfrom k off (ShellReceive.request .linux fd)) u t at answer
  obtain ⟨v,pc,hpc,regs,returned⟩ := answer.registers
  have eq := Option.some.inj (hpc.symm.trans h.pc)
  subst pc
  have fr : Frame c p off u t := fun j away => answer.outside j
    (fun x hx => away x (tailSafe e h.room hx))
  let next := plus p.entry 114 + 4
  have ft := ((h.toSaved.putReg .x10 v (by decide)).putReg .nextPC next (by decide)).putReg .PC next (by decide)
  have controls : ∀ r ∉ mutableRegs, t.regs.get? r = s.regs.get? r := by
    rw [regs];exact ft.stable.controls
  have keep (r : Register) (x : r ≠ .PC) (y : r ≠ .nextPC) (z : r ≠ .x10) :
      t.regs.get? r = u.regs.get? r := by
    rw [regs]
    exact (read_put_other _ .PC _ _ x).trans
      ((read_put_other _ .nextPC _ _ y).trans (read_put_other _ .x10 _ _ z))
  apply tail
  refine ⟨⟨⟨h.toSaved.tail e fr controls answer.retains,?_,?_⟩,
    (keep _ (by decide) (by decide) (by decide)).trans h.ctx,
    (keep _ (by decide) (by decide) (by decide)).trans h.list,
    (keep _ (by decide) (by decide) (by decide)).trans h.index,tailJournal e h.log fr⟩,
    h.hit,(keep _ (by decide) (by decide) (by decide)).trans h.handle,
    (keep _ (by decide) (by decide) (by decide)).trans h.ptr,h.room,⟨v,?_,returned⟩⟩
  · rw [regs,read_put]
    change some (plus p.entry 114+4) = some (plus p.entry 118)
    simp [plus,BitVec.add_assoc]
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.sp
  · rw [regs]
    exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans (read_put _ _ _))

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
