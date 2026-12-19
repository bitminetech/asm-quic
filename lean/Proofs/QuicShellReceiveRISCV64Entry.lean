import Proofs.QuicShellAddressRISCV64Equal
import Proofs.QuicShellReceiveRISCV64Publish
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

open Quic.ShellSockaddr (nativeLength nativeFamily Within)
variable {d : Datagram}

theorem callEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (r 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + sign_extend (m := 64) offset)) .x1 next) := by
  have link (m : RAMMachine) : (wX_bits (r 1) next).run m = .ok () (put m .x1 next) := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, link]


def callee (p : Key) (t : RAMMachine) :=
  let base := (image .receive .linuxRV).adapter+p.slide
  put (put (put (stage p t 168 4) .nextPC base) .x1 (plus p.entry 172)) .PC base

theorem calleeOther (p : Key) (t : RAMMachine) (r : Register)
    (ok : r ∉ [Register.PC,.nextPC,.x1]) :
    (callee p t).regs.get? r = t.regs.get? r := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ok
  simp only [callee,stage,read_put_other _ _ _ _ ok.1,
    read_put_other _ _ _ _ ok.2.1,read_put_other _ _ _ _ ok.2.2]

theorem step168 (e : Loaded c l p s) (f : At c p s t 13 168) :
    Segment (engine c p env) p.ret t [cpu .receive .linuxRV p 168 4 .none] (callee p t) ∧
    Saved c p s (callee p t) 13 := by
  let u := stage p t 168 4
  let base := (image .receive .linuxRV).adapter+p.slide
  have fu := f.toSaved.nextPC 168 4
  have atPC : u.regs.get? .PC = some (plus p.entry 168) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have atNext : u.regs.get? .nextPC = some (plus p.entry 172) := read_put _ _ _
  have target : plus p.entry 168 + sign_extend (m := 64) ((-872) : BitVec 21) = base := by
    have entry : p.entry = (image .receive .linuxRV).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change p.entry + BitVec.ofNat 64 168 + (-872 : Address) = _
    rw [entry,BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm p.slide]
    rfl
  have aligned := (e.childFetch _ fu.stable 0 (by decide)).1
  have effect := callEffect u _ _ (-872) atPC atNext
    (by rw [target]; simpa [plus,base] using aligned) (zca e fu.stable)
  rw [target] at effect
  have dec : DecodedAt c p t 168 4 (.JAL (-872,r 1)) :=
    full (by decide) (by decide) (decode_c99ff0ef t (noLanding e f.stable))
  have obs : observe .receive p t = some ⟨plus p.entry 168,4,[]⟩ := by
    simp only [observe,f.pc,Bind.bind,Option.bind,offsetAt _ 168 (by decide)]
    rfl
  have dest := (read_put_other (put u .nextPC base) .x1 .nextPC (plus p.entry 172) (by decide)).trans
    (read_put u .nextPC base)
  have retired := retireAt e f.stable f.pc (by decide) dec effect dest
  exact ⟨cpuStep e (by decide) f.pc (by decide) obs retired (.nil _),
    ((fu.putReg .nextPC base (by decide)).putReg .x1 (plus p.entry 172) (by decide)).putReg
      .PC base (by decide)⟩


structure Entered (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : RAMMachine) : Prop extends Saved c p s t 13 where
  pc : t.regs.get? .PC = some ((image .receive .linuxRV).adapter + p.slide)
  sp : t.regs.get? .x2 = some (p.frame .receive .linuxRV)
  ret : t.regs.get? .x1 = some (plus p.entry (adapterRet .linuxRV))
  ctx : t.regs.get? .x9 = some p.arg
  list : t.regs.get? .x18 = some p.list
  index : t.regs.get? .x19 = some (BitVec.ofNat 64 i)
  handle : t.regs.get? .x20 = some fd
  hit : w.sockets[i]? = some fd
  input : t.regs.get? .x10 = some (buffers .linuxRV p off).input
  output : t.regs.get? .x11 = some (buffers .linuxRV p off).output
  header : (mappedBytes (c.snapshot t) (buffers .linuxRV p off).input 2).zeroExtend 64 =
    BitVec.ofNat 64 (nativeFamily .linux d.family)
  source : ∀ j, 2 ≤ j → j < nativeLength d.family →
    read t (c.physical (plus (buffers .linuxRV p off).input j)) = d.source j
  pending : ∃ old, Pending p w past i off d ((model c).reader s) old ((model c).reader t)

theorem call_linux (e : Loaded c l p s)
    (h : PreparedCall c p s w past i off fd d t) :
    ∃ u, Segment (engine c p env) p.ret t (decodePlan p .linuxRV) u ∧
      Entered c p s w past i off fd d u := by
  obtain ⟨edge,save⟩ := step168 (env := env) e h.toAt
  refine ⟨callee p t,edge,save,read_put _ _ _,
    (calleeOther p t .x2 (by decide)).trans h.sp,
    (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _),
    (calleeOther p t .x9 (by decide)).trans h.ctx,
    (calleeOther p t .x18 (by decide)).trans h.list,
    (calleeOther p t .x19 (by decide)).trans h.index,
    (calleeOther p t .x20 (by decide)).trans h.handle,h.hit,
    (calleeOther p t .x10 (by decide)).trans h.input,
    (calleeOther p t .x11 (by decide)).trans h.output,h.header,h.source,h.pending⟩

theorem peerPhysical (e : Loaded c l p s) (room : off+2112 ≤ p.extent) {x : Address}
    (hit : Within (plus (c.physical p.list) off + 24) 32 x) :
    ∃ j, off+24 ≤ j ∧ j < off+56 ∧ x = plus (c.physical p.list) j := by
  obtain ⟨j,hj,rfl⟩ := hit
  refine ⟨off+24+j,by omega,by omega,?_⟩
  change plus (c.physical p.list) off + BitVec.ofNat 64 24 + BitVec.ofNat 64 j = _
  rw [plus_add,plus_add]

theorem adapterEntry {cl : Load .linuxRV} (e : Loaded c l p s)
    (h : Entered c p s w past i off fd d t) (bind : Receive.Binding cl p)
    (platform : StableOrdinaryRAM t (c.snapshot t) c.childProtected c.scope) :
    ShellAddress.RISCV64.Admitted cl ⟨child c p t off platform,d.family⟩ := by
  have g := e.geometry
  obtain ⟨old,pending⟩ := h.pending
  have room := pending.room
  have aligned := pending.log.align
  have ext := regions g e.child (stackAlign g) room aligned d.family
  have inp := sourceRoom g off
  have top := Nat.lt_of_le_of_lt inp.2 (show (p.stack .receive .linuxRV).base.toNat +
      (p.stack .receive .linuxRV).size < 2^64 by rw [g.stack_nat];exact p.sp.isLt)
  have ofit : (plus (c.physical p.list) off + 24).toNat + 32 ≤ 2^64 := by
    have fit := inside_offset e.native.eventsValid (d := off+24) (w := 32)
      (by change _ ≤ p.extent;omega) (by decide)
    change (plus (c.physical p.list) off + BitVec.ofNat 64 24).toNat + 32 ≤ 2^64
    rw [plus_add]
    exact Nat.le_trans fit.2 e.native.eventsValid
  have al : (p.frame .receive .linuxRV).toNat % 16 = 0 := by
    rw [g.frame_nat]
    have align : p.sp.toNat%16 = 0 := g.align
    change (p.sp.toNat-160)%16 = 0
    omega
  refine ⟨placement g e.child bind _ bind.target.symm rfl,?_,e.childAlign,ofit⟩
  have f := h.stable
  refine ⟨ext,h.pc,h.input,h.output,h.sp,h.ret,al,
    e.alignedCode 172 (by decide),e.child.code,?_,
    (f.controls _ (by decide)).trans e.misa,(f.controls _ (by decide)).trans e.supervisor,
    (f.controls _ (by decide)).trans e.machine,(f.controls _ (by decide)).trans e.privilege,
    ?_,e.mode t f,?_,?_,?_,?_,?_,?_⟩
  · have family := congrArg (fun x : Word => x.setWidth 16) h.header
    change mappedBytes (c.snapshot t) (buffers .linuxRV p off).input 2 = _
    simpa [BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le] using family
  · obtain ⟨bits,reg,clear⟩ := e.mstatus
    exact ⟨bits,(f.controls _ (by decide)).trans reg,clear⟩
  · exact fun i hi => (e.childFetch _ f i hi).1
  · intro i hi
    have ok := (e.childFetch _ f i hi).2
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  · exact fun i hi => (e.childFetch _ f i hi).2.2.2.2
  · intro j width hit
    have limits : j+width ≤ 32 ∧ (width = 2 ∨ width = 4 ∨ width = 8) ∧ j%width = 0 := by
      split at hit <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at hit
      · rcases hit with eq|eq|eq <;> obtain ⟨rfl,rfl⟩ := eq <;> decide
      · rcases hit with eq|eq|eq|eq <;> obtain ⟨rfl,rfl⟩ := eq <;> decide
    have sub := subroom inp top j width limits.1
    have start := ext.inputExtent.1
    have eq := Quic.HeapAlloc.Registered.offset_nat
      (r := Region.mk (buffers .linuxRV p off).input 32) (Nat.le_of_lt top)
      (d := j) (w := width) limits.1 (by omega)
    change (plus (buffers .linuxRV p off).input j).toNat = (buffers .linuxRV p off).input.toNat+j at eq
    apply e.childRead t f _ _ sub limits.2.1
    · rw [eq]
      change ((buffers .linuxRV p off).input.toNat + j)%width = 0
      rcases limits.2.1 with rfl|rfl|rfl <;> omega
    · rw [eq];exact Nat.le_add_right (buffers .linuxRV p off).input.toNat _
  · intro u fr j width hit
    have limits : j+width ≤ 32 ∧ width ∈ [4,8] ∧ (24+j)%width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have align : (off+24+j)%width = 0 := by
      have h := limits.2.1
      simp at h
      rcases h with rfl|rfl <;> omega
    have grant := e.childWrite t f u fr (off+24+j) width (by omega) limits.2.1 align
    rw [← plus_add,← plus_add,← plus_add,← plus_add] at grant
    exact grant
  · intro x hx hy
    obtain ⟨j,lo,hi,rfl⟩ := peerPhysical e room hx
    have part := eventAt e (i := j) (by omega)
    rcases hy with bad | ⟨q,hq,eq⟩
    · exact e.native.writable _ part bad
    · exact e.native.apart _ part ((BitVec.eq_of_toNat_eq eq).symm ▸ hq)

end Quic.ShellUDP.Receive.RISCV64.ReceiveProof
