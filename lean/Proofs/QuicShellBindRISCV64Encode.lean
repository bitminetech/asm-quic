import Proofs.QuicShellBindDestination
import Proofs.QuicShellBindRISCV64EncodeCall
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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {o : Outcome}
open Quic.ShellSockaddr (nativeLength lengthOutput Within)
open Quic.ShellSockaddr.RISCV64 (patch read patchLookup resultMemory outputMemory clearMemory)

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

theorem resultHigh (v : ShellSockaddr.RISCV64.Context) (f : ShellSockaddr.Family)
    (i : Nat) (high : 2^64 ≤ i) :
    (resultMemory v f).mem[i]? = v.entry.mem[i]? := by
  cases f <;> simp only [resultMemory,outputMemory,clearMemory,patchHigh _ _ _ i high]

theorem resultLength (v : ShellSockaddr.RISCV64.Context) (f : ShellSockaddr.Family) :
    Holds (resultMemory v f) v.physicalLength (BitVec.ofNat 64 (nativeLength f)) := by
  intro i hi
  rw [resultMemory,patchLookup _ _ _ _ _ (by decide),BitVec.add_comm v.physicalLength,
    BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),if_pos hi]
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]

structure Encoded (c : Layout) (p : Key) (s : RAMMachine) (w : Input)
    (r : Report) (fd : Word) (t : RAMMachine) : Prop
    extends Positioned c p s t (transfer .linuxRV (.encode w.address)).resume r (some fd) where
  size : Holds t (plus c.stack 144) (BitVec.ofNat 64 (nativeLength w.address.family))
  dest : reads (fun v => read t (c.physical v)) (plus (p.frame .bind .linuxRV) 112)
    (requestData .linux w.address)

theorem encodeReturned (e : Loaded c l p s)
    (h : EncodedEntry c p s w r fd u)
    (pk : Inputs .linux ((model c).reader s) p w)
    (run : ChildRun c p u .encode (.encode w.address) t) :
    Encoded c p s w r fd t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := encodeEntry e h pk bind
  obtain ⟨normal,value,mem⟩ := ShellSockaddr.RISCV64.completed entry done
  let v := encoder c p u w.address
  have fr : ∀ x : Address, ¬ Within (plus c.stack 112) 32 x → ¬ Within (plus c.stack 144) 8 x →
      t.mem[x.toNat]? = u.mem[x.toNat]? := value.2.2
  have same (x : Address) (away : ¬ c.frame.Contains x) : t.mem[x.toNat]? = u.mem[x.toNat]? :=
    fr x (fun hit => away (Bind.withinRegion e.stackValid
      (physPart e (i := 112) (j := 32) (by decide) (by decide)) hit))
      (fun hit => away (Bind.withinRegion e.stackValid
      (physPart e (i := 144) (j := 8) (by decide) (by decide)) hit))
  have keep := normal.2.2
  have stable : Stable c s t := by
    constructor
    · intro reg hr
      refine Eq.trans (keep reg ?_ ?_ ?_ ?_ ?_ ?_ ?_) (h.stable.controls reg hr)
      all_goals intro eq;subst reg;exact hr (by decide)
    · intro i hi
      rw [← h.stable.protectedBytes i hi]
      by_cases small : i < 2^64
      · have eq := same (BitVec.ofNat 64 i) (by
          intro hit
          have bad := e.stackSafe _ hit
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at bad
          exact bad hi)
        rwa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at eq
      · rw [mem]
        exact resultHigh v w.address.family i (by omega)
    · apply h.stable.resident.trans
      intro i hi
      rw [mem]
      exact ShellSockaddr.RISCV64.resultRetains v w.address.family i hi
  have save : Saved c p s t 13 := by
    refine ⟨stable,?_,fun x hx => (same x (fun hit => hx (.inl hit))).trans (h.frame x hx)⟩
    intro i hi j hj
    have before (k n : Nat) (hk : 112 ≤ k) (hx : k+n ≤ 160) :
        ¬ Within (plus c.stack k) n (phys c i + BitVec.ofNat 64 j) := by
      rintro ⟨b,lt,eq⟩
      change plus c.stack (8 * i) + BitVec.ofNat 64 j = _ at eq
      rw [Bind.plus_add,Bind.plus_add] at eq
      have neq := congrArg BitVec.toNat eq
      rw [physicalAddr e (by omega),physicalAddr e (by omega)] at neq
      omega
    exact (fr _ (before 112 32 (by decide) (by decide))
      (before 144 8 (by decide) (by decide))).trans (h.saved i hi j hj)
  have size : Holds t (plus c.stack 144) (BitVec.ofNat 64 (nativeLength w.address.family)) := by
    intro i hi
    rw [mem]
    exact resultLength v w.address.family i hi
  have dest := Bind.encodedBytes e.geometry pk .linux c.mapping.byteAt (read t)
    (plus c.stack 112) (inputByte e) value.1
  have out : reads (fun v => read t (c.physical v)) (plus (p.frame .bind .linuxRV) 112)
      (requestData .linux w.address) := by
    intro i hi
    have len := hi
    rw [Bind.requestSize] at len
    have n : 112 + i < 160 := by
      cases eq : w.address.family <;> rw [eq] at len <;> simp [nativeLength] at len <;> omega
    have eq := e.native.stackMap _ n
    rw [← Bind.plus_add,← Bind.plus_add] at eq
    change read t (c.physical (plus (p.frame .bind .linuxRV) 112 + BitVec.ofNat 64 i)) = _
    rw [eq]
    exact dest i hi
  have nextAt : At c p s t 13 198 := ⟨save,normal.1,
    (keep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp⟩
  refine ⟨⟨nextAt,⟨?_,?_,?_,?_,Draft.stack e h.draft same⟩⟩,size,out⟩
  · exact (keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ctx
  · exact (keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.input
  · exact (keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.output
  · intro x hx;exact (keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (h.handle x hx)

theorem childGate (g : Geometry .bind .linuxRV p) {fn : Child} {v : Word}
    (member : (fn,v) ∈ (image .bind .linuxRV).children)

    (pc : u.regs.get? .PC = some (v+p.slide)) :
    (engine c p env).pc u ≠ some p.ret ∧
    (engine c p env).step u = some (.native none (.child fn)) := by
  have mem : (v+p.slide,Port.child fn) ∈ gates .linuxRV p :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(fn,v),member,rfl⟩)
  obtain ⟨hit,back⟩ := g.gatesBound _ _ mem
  refine ⟨fun eq => back (Option.some.inj (pc.symm.trans eq)),?_⟩
  change advance .bind p u = _
  simp only [advance,pc,hit,Bind.bind,Option.bind]
  all_goals rfl

theorem encodeCall (e : Loaded c l p s)
    (h : EncodedEntry c p s w r fd u)
    (pk : Inputs .linux ((model c).reader s) p w) :
    Block (model c) p u env (.encode w.address) [.native none (.child .encode) (.encode w.address)]
      (Encoded c p s w r fd) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.encodeLoad w.address
  have entry := encodeEntry e h pk bind
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry e.encodeText.entry h.pc
  refine Executes.invoke (eng := engine c p env) (port := .child .encode) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨cl,bind,entry⟩
  · have total : ShellSockaddr.RISCV64.registered.Bounded :=
      ShellSockaddr.RISCV64.equal.terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨encoder c p u w.address,w.address.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (encodeReturned e h pk run)

theorem encode_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (h : Positioned c p s u 188 r (some fd)) :
    let q := Query.encode w.address
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (Encoded c p s w r fd) := by
  intro q
  obtain ⟨a,run,pos⟩ := call_encode_linux (env := env) e w h
  refine Block.chain (zs := []) run (encodeCall e pos input) rfl ?_
  exact fun t reply => ⟨t,.nil _,reply⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
