import Proofs.QuicShellBindRISCV64Change
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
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

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)
variable {idx : Option Nat}

open Quic.ShellSockaddr.RISCV64 (patch read)
open Quic.ShellAddress.RISCV64 (outputMemory clearMemory)
set_option linter.unusedSimpArgs false

theorem decoderHigh (v : ShellAddress.RISCV64.Context) (f : ShellSockaddr.Family)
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

structure Decoded (c : Layout) (p : Key) (s u : RAMMachine) (w : Input)
    (env : Replies) (idx : Option Nat) (t : RAMMachine) : Prop
    extends At c p s t 13 (transfer .linuxRV (.decode w.address.family idx)).resume where
  ctx : t.regs.get? .x9 = u.regs.get? .x9
  output : t.regs.get? .x19 = u.regs.get? .x19
  data : Named c p w env t
  change : Change p ((model c).reader u) ((model c).reader t)
    (match idx with | some n => 16+40*n+8 | none => 0) (if idx.isSome then 32 else 0)
  head : idx = none → ((model c).reader t).word p.list = ((model c).reader u).word p.list
  bytes : ∀ i : Fin 32, ((model c).reader t).byteAt (plus (decodeBuffers .linuxRV p idx).output i.val) =
    ShellBind.localByte w env i.val

theorem decodeReturned (e : Loaded c l p s)
    (h : DecoderEntry c p s w env idx u)
    (run : ChildRun c p u .decode (.decode w.address.family idx) t) :
    Decoded c p s u w env idx t := by
  obtain ⟨cl,platform,xs,bind,done⟩ := run
  have entry := decodeEntry e h bind platform
  obtain ⟨normal,value,mem⟩ := ShellAddress.RISCV64.completed entry done
  let v := decoder c p u w.address.family idx platform
  have fr : ∀ x : Word, ¬ Within (resultPtr c p idx) 32 x →
      t.mem[x.toNat]? = u.mem[x.toNat]? := value.2
  have here := ptrRoom e h.fit
  have valid := validAt e idx
  have stack (x : Word) (hx : c.frame.Contains x) : t.mem[x.toNat]? = u.mem[x.toNat]? :=
    fr x (fun hit => ptrFree e (withinRegion valid here hit) (.inr ⟨x,hx,rfl⟩))
  have keep := normal.2.2
  have save : Saved c p s t 13 := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
    · intro r hr
      refine Eq.trans (keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_) (h.stable.controls r hr)
      all_goals intro eq;subst r;exact hr (by decide)
    · intro i hi
      rw [← h.stable.protectedBytes i hi]
      by_cases small : i < 2^64
      · have eq := fr (BitVec.ofNat 64 i) (by
          intro hit
          apply ptrFree e (withinRegion valid here hit)
          left
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];exact hi)
        rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
      · rw [mem]
        exact decoderHigh v w.address.family i (by omega)
    · apply h.stable.resident.trans
      intro i hi
      rw [mem]
      exact resultRetains v w.address.family i hi
    · intro i hi j hj
      exact (stack _ (stackByte e i hi j hj)).trans (h.saved i hi j hj)
    · intro x hx
      refine (fr x ?_).trans (h.frame x hx)
      intro hit
      have changed := withinRegion valid here hit
      apply hx
      cases idx
      · exact .inr (.inl changed)
      · exact .inr (.inr changed)
  have held (r : Register) (ok : r ∉ [Register.PC,.nextPC,.x10,.x13,.x14,.x15,.x12]) :
      t.regs.get? r = u.regs.get? r := by
    apply keep <;> intro eq <;> subst r <;> exact ok (by decide)
  refine ⟨⟨save,normal.1,(held _ (by decide)).trans h.sp⟩,held _ (by decide),
    held _ (by decide),namedFrame e h.data stack,?_,?_,?_⟩
  · apply tableChange e
    intro j hj sep
    apply fr
    intro hit
    have member := withinRegion valid here hit
    cases idx with
    | none => exact e.contextReport _ (contextByte e hj) member
    | some n =>
      obtain ⟨k,hk,eq⟩ := hit
      have bound := h.fit n rfl
      change plus (c.physical p.arg) j = plus (c.physical p.arg) (16+40*n) + BitVec.ofNat 64 8 + BitVec.ofNat 64 k at eq
      rw [Bind.plus_add _ _ 8,Bind.plus_add _ _ k] at eq
      have := plusInj _ (by omega) (by omega) eq
      simp at sep;omega
  · rintro rfl
    apply congrArg some
    apply wordCongr
    intro j hj
    apply fr
    rintro ⟨k,hk,eq⟩
    change plus (c.physical p.list) j = plus (c.physical p.list) 8 + BitVec.ofNat 64 k at eq
    rw [Bind.plus_add] at eq
    have := plusInj _ (by omega) (by omega) eq
    omega
  · intro i
    have mapped : c.physical (plus (decodeBuffers .linuxRV p idx).output i.val) =
        plus (resultPtr c p idx) i.val := by
      cases idx with
      | none =>
        change c.physical (plus p.list 8 + BitVec.ofNat 64 i.val) =
          plus (c.physical p.list) 8 + BitVec.ofNat 64 i.val
        rw [Bind.plus_add,Bind.plus_add,e.native.linear _ (by omega)]
      | some n =>
        have bound := h.fit n rfl
        change c.physical (plus p.arg (16+40*n) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i.val) =
          plus (c.physical p.arg) (16+40*n) + BitVec.ofNat 64 8 + BitVec.ofNat 64 i.val
        rw [Bind.plus_add _ _ 8,Bind.plus_add _ _ 8,Bind.plus_add _ _ i.val,Bind.plus_add _ _ i.val,
          e.contextMap _ (by omega)]
    change read t (c.physical _) = _
    rw [mapped]
    exact (value.1 i).trans (Bind.localAddress (a := .linuxRV) (p := p) (w := w) (env := env)
      (read := fun x => read u (c.physical x)) h.data.source idx i.val)

theorem decodeCall (e : Loaded c l p s)
    (h : DecoderEntry c p s w env idx u) :
    Block (model c) p u env (.decode w.address.family idx) [.native none (.child .decode) (.decode w.address.family idx)]
      (Decoded c p s u w env idx) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.decodeLoad w.address.family idx
  have ram := e.childPlatform u h.stable
  have entry := decodeEntry e h bind ram
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry e.decodeText.entry h.pc
  refine Executes.invoke (eng := engine c p env) (port := .child .decode) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨cl,ram,bind,entry⟩
  · have total : ShellAddress.RISCV64.registered.Bounded :=
      ShellAddress.RISCV64.equal.terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨decoder c p u w.address.family idx ram,w.address.family⟩ entry
    exact ⟨t,cl,ram,xs,bind,run⟩
  · exact fun t run => tail t (decodeReturned e h run)


end Quic.ShellUDP.Bind.RISCV64.BindProof
