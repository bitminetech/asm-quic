import Proofs.QuicShellReceiveRISCV64Entry
import Proofs.QuicShellReceiveHeader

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

open Quic.ShellSockaddr (Within)
open Quic.ShellSockaddr.RISCV64 (patch)
open Quic.ShellAddress.RISCV64 (outputMemory clearMemory)
variable {d : Datagram}

theorem patchHigh (s : RAMMachine) (base : Word) {n : Nat} (v : BitVec (8*n))
    (i : Nat) (high : 2^64 ≤ i) :
    (patch s base (n := n) v).mem[i]? = s.mem[i]? := by
  unfold patch
  generalize List.range n = xs
  induction xs generalizing s with
  | nil => rfl
  | cons j rest ih =>
    rw [List.foldl_cons,ih]
    exact patchRAM_outside _ _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (BitVec.isLt _) high))

theorem resultHigh (v : ShellAddress.RISCV64.Context) (f : ShellSockaddr.Family)
    (i : Nat) (high : 2^64 ≤ i) :
    (outputMemory v f).mem[i]? = v.entry.mem[i]? := by
  cases f <;> simp only [outputMemory,clearMemory,patchHigh _ _ _ i high]

theorem patchRetains (s : RAMMachine) (p : Address) {n : Nat} (v : BitVec (8*n)) :
    RetainsRAM s (patch s p (n := n) v) :=
  RetainsRAM.patchList s p (List.range n) (fun i => v.extractLsb' (8 * i) 8)

theorem resultRetains (c : ShellAddress.RISCV64.Context) (f : ShellSockaddr.Family) :
    RetainsRAM c.entry (outputMemory c f) := by
  cases f <;> simp only [outputMemory,clearMemory]
  all_goals
    repeat apply RetainsRAM.trans _ (patchRetains _ _ _)
    exact RetainsRAM.refl _

theorem returned (e : Loaded c l p s)
    (h : Entered c p s w past i off fd d u)
    (run : ChildRun c p u (.decode off d.family) t) :
    Decoded c p s w past i off fd d t := by
  obtain ⟨cl,platform,xs,bind,done⟩ := run
  have entry := adapterEntry e h bind platform
  obtain ⟨normal,value,mem⟩ := ShellAddress.RISCV64.completed entry done
  let v := child c p u off platform
  obtain ⟨old,pending⟩ := h.pending
  have room := pending.room
  have lim := e.geometry.endPtr
  have fr : ∀ x : Address, ¬ Within (plus (c.physical p.list) off+24) 32 x →
      t.mem[x.toNat]? = u.mem[x.toNat]? := value.2
  have tail : Frame c p off u t := by
    intro j away
    by_cases small : j < 2^64
    · have eq := fr (BitVec.ofNat 64 j) (by
        intro hit
        obtain ⟨k,lo,hi,same⟩ := peerPhysical e room hit
        exact away _ (.inr ⟨k,by omega,by omega,same⟩)
          (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]))
      rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
    · rw [mem]
      exact resultHigh v d.family j (by omega)
  have keep := normal.2.2
  have save : Saved c p s t 13 := by
    apply Saved.tail e h.toSaved tail
    · intro r hr
      refine Eq.trans (keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_) (h.stable.controls r hr)
      all_goals intro eq;subst r;exact hr (by decide)
    · intro j hj
      rw [mem];exact resultRetains v d.family j hj
  have bytes (j : Nat) (fit : j < p.extent) (sep : j < off+24 ∨ off+24+32 ≤ j) :
      read t (c.physical (plus p.list j)) = read u (c.physical (plus p.list j)) := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [fr _ ?_]
    intro hit
    obtain ⟨k,lo,hi,same⟩ := peerPhysical e room hit
    rw [e.native.linear _ fit] at same
    have := plusInj _ (by omega) (by omega) same
    omega
  have same : Outside p (off+24) 32 ((model c).reader u) ((model c).reader t) :=
    ⟨fun j _ fit sep => congrArg some (wordPreserved e fit (fun k _ _ => bytes k (by omega) (by omega))),bytes⟩
  have peer (j : Fin 32) :
      read t (c.physical (plus (plus p.list off+24) j.val)) = d.peer j.val := by
    have addr : c.physical (plus (plus p.list off+24) j.val) =
        plus (c.physical p.list) off+24+BitVec.ofNat 64 j.val := by
      change c.physical (plus p.list off+BitVec.ofNat 64 24+BitVec.ofNat 64 j.val) =
        plus (c.physical p.list) off+BitVec.ofNat 64 24+BitVec.ofNat 64 j.val
      rw [plus_add,plus_add,plus_add,plus_add,e.native.linear _ (by omega)]
    rw [addr]
    exact (value.1 j).trans (peerByte (a := .linuxRV) (p := p) (off := off)
      (read := fun x => read u (c.physical x)) h.source j.val)
  have log := pending.finish (fd := fd) same peer
  have held (r : Register) (ok : r ∉ [Register.PC,.nextPC,.x10,.x13,.x14,.x15,.x12]) :
      t.regs.get? r = u.regs.get? r := by
    apply keep <;> intro eq <;> subst r <;> exact ok (by decide)
  exact ⟨⟨⟨save,normal.1,(held _ (by decide)).trans h.sp⟩,(held _ (by decide)).trans h.ctx,
    (held _ (by decide)).trans h.list,(held _ (by decide)).trans h.index,log⟩,h.hit,
    (held _ (by decide)).trans h.handle⟩

theorem adapter (e : Loaded c l p s)
    (h : Entered c p s w past i off fd d u) :
    Block (model c) p u env (.decode off d.family)
      [.native none .adapter (.decode off d.family)] (Decoded c p s w past i off fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have ram := e.childPlatform u h.stable
  have entry := adapterEntry e h bind ram
  refine Executes.invoke (eng := engine c p env) (port := .adapter) (ev := none) (xs := ys)
    ?_ ?_ ?_ ?_ ?_
  · change u.regs.get? .PC ≠ _
    rw [h.pc]
    exact fun eq => e.geometry.adapter.2.1 (Option.some.inj eq)
  · change advance .receive p u = _
    simp [advance,h.pc]
  · exact ⟨cl,ram,bind,entry⟩
  · have total : ShellAddress.RISCV64.registered.Bounded :=
      ShellAddress.RISCV64.equal.terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨child c p u off ram,d.family⟩ entry
    exact ⟨t,cl,ram,xs,bind,run⟩
  · exact fun t run => tail t (returned e h run)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
