import Proofs.QuicShellSendDestination
import Proofs.QuicShellSendRISCV64Call
import Proofs.QuicShellSendCursor

noncomputable section
namespace Quic.ShellUDP.RISCV64.SendProof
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

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}
set_option linter.unusedSimpArgs false


open Quic.ShellSockaddr (nativeLength Within)
open Quic.ShellSend (request)
open Quic.ShellSockaddr.RISCV64 (patch read patchLookup resultMemory outputMemory clearMemory)
variable {off next : Nat} {d : Packet} {fd : Word}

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
    (off next : Nat) (fd : Word) (d : Packet) (t : RAMMachine) : Prop
    extends Picked c p s w off next 106 t where
  descriptor : t.regs.get? .x22 = some fd
  size : Holds t (plus c.stack 144) (BitVec.ofNat 64 (nativeLength d.peer.family))
  dest : reads (fun v => read t (c.physical v)) (plus (p.frame .send .linuxRV) 112)
    (request .linux fd d).destination

theorem returned (e : Loaded c l p s)
    (h : Entered c p s w off next fd u)
    (pk : Send.PacketAt ((model c).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent)
    (run : ChildRun c p u (.encode off d.peer.family) t) :
    Encoded c p s w off next fd d t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := adapterEntry e h pk room bind
  obtain ⟨normal,value,mem⟩ := ShellSockaddr.RISCV64.completed entry done
  let v := child c p u off
  have fr : ∀ x : Address, ¬ Within (plus c.stack 112) 32 x → ¬ Within (plus c.stack 144) 8 x →
      t.mem[x.toNat]? = u.mem[x.toNat]? := value.2.2
  have same (x : Address) (away : ¬ c.frame.Contains x) : t.mem[x.toNat]? = u.mem[x.toNat]? :=
    fr x (fun hit => away (Send.withinRegion e.stackValid
      (physPart e (i := 112) (j := 32) (by decide) (by decide)) hit))
      (fun hit => away (Send.withinRegion e.stackValid
      (physPart e (i := 144) (j := 8) (by decide) (by decide)) hit))
  have keep := normal.2.2
  have stable : Stable c s t := by
    constructor
    · intro r hr
      refine Eq.trans (keep r ?_ ?_ ?_ ?_ ?_ ?_ ?_) (h.stable.controls r hr)
      all_goals intro eq;subst r;exact hr (by decide)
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
        exact resultHigh v d.peer.family i (by omega)
    · apply h.stable.resident.trans
      intro i hi
      rw [mem]
      exact ShellSockaddr.RISCV64.resultRetains v d.peer.family i hi
  have save : Saved c p s t 13 := by
    refine ⟨stable,?_,fun x hx => (same x hx).trans (h.frame x hx)⟩
    intro i hi j hj
    have before (k n : Nat) (hk : 112 ≤ k) (hx : k+n ≤ 160) :
        ¬ Within (plus c.stack k) n (phys c i + BitVec.ofNat 64 j) := by
      rintro ⟨b,lt,eq⟩
      change plus c.stack (8 * i) + BitVec.ofNat 64 j = _ at eq
      rw [Send.plus_add,Send.plus_add] at eq
      have neq := congrArg BitVec.toNat eq
      rw [physicalAddr e (by omega),physicalAddr e (by omega)] at neq
      omega
    exact (fr _ (before 112 32 (by decide) (by decide))
      (before 144 8 (by decide) (by decide))).trans (h.saved i hi j hj)
  have size : Holds t (plus c.stack 144) (BitVec.ofNat 64 (nativeLength d.peer.family)) := by
    intro i hi
    rw [mem]
    exact resultLength v d.peer.family i hi
  have dest := Send.destination e.geometry room pk .linux fd c.mapping.byteAt (read t)
    (plus c.stack 112) (partByte e) value.1
  have out : reads (fun v => read t (c.physical v)) (plus (p.frame .send .linuxRV) 112)
      (request .linux fd d).destination := by
    intro i hi
    have len := hi
    rw [Send.requestSize] at len
    have n : 112 + i < 160 := by
      cases eq : d.peer.family <;> rw [eq] at len <;> simp [nativeLength] at len <;> omega
    have eq := e.stackMap _ n
    rw [← Send.plus_add,← Send.plus_add] at eq
    change read t (c.physical (plus (p.frame .send .linuxRV) 112 + BitVec.ofNat 64 i)) = _
    rw [eq]
    exact dest i hi
  have nextAt : At c p s t 13 106 := ⟨save,normal.1,
    (keep .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp⟩
  refine ⟨⟨⟨nextAt,?_,?_,?_,h.aligned⟩,?_,h.startAligned⟩,?_,size,out⟩
  · exact (keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ctx
  · exact (keep .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.here
  · exact (keep .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.limit
  · exact (keep .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.row
  · exact (keep .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.descriptor

theorem adapter (e : Loaded c l p s)
    (h : Entered c p s w off next fd u)
    (pk : Send.PacketAt ((model c).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) :
    Send.Block (model c) p u (.encode off d.peer.family)
      [.native none .adapter (.encode off d.peer.family)] (Encoded c p s w off next fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have entry := adapterEntry e h pk room bind
  refine Executes.invoke (eng := engine c p) (port := .adapter) (ev := none) (xs := ys)
    ?_ ?_ ?_ ?_ ?_
  · change u.regs.get? .PC ≠ _
    rw [h.pc]
    exact fun eq => e.geometry.adapter.2.1 (Option.some.inj eq)
  · change advance .send p u = _
    simp [advance,h.pc]
  · exact ⟨cl,bind,entry⟩
  · have total : ShellSockaddr.RISCV64.registered.Bounded :=
      ShellSockaddr.RISCV64.equal.terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨child c p u off,d.peer.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (returned e h pk room run)

end Quic.ShellUDP.RISCV64.SendProof
