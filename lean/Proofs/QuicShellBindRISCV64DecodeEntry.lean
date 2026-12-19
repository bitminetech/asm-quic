import Proofs.QuicShellAddressRISCV64Equal
import Proofs.QuicShellBindLocal
import Proofs.QuicShellBindRISCV64Name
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

open Quic.ShellSockaddr (nativeLength Within)
variable {idx : Option Nat}

structure DecoderEntry (c : Layout) (p : Key) (s : RAMMachine) (w : Input) (env : Replies)
    (idx : Option Nat) (t : RAMMachine) : Prop extends Saved c p s t 13 where
  pc : t.regs.get? .PC = some (ShellAddress.Registered.linkedEntry .linuxRV + p.slide)
  sp : t.regs.get? .x2 = some (p.frame .bind .linuxRV)
  ret : t.regs.get? .x1 = some (resume .linuxRV p (.decode w.address.family idx))
  input : t.regs.get? .x10 = some (decodeBuffers .linuxRV p idx).input
  output : t.regs.get? .x11 = some (decodeBuffers .linuxRV p idx).output
  data : Named c p w env t
  fit : fitsSlot idx

def resultPtr (c : Layout) (p : Key) : Option Nat → Word
  | some n => plus (c.physical p.arg) (16+40*n) + 8
  | none => c.physical p.list + 8

def regionAt (c : Layout) (p : Key) : Option Nat → Region
  | some _ => c.context p
  | none => c.report p

theorem validAt (e : Loaded c l p s) (idx : Option Nat) : (regionAt c p idx).Valid := by
  cases idx
  · exact e.native.eventsValid
  · exact e.contextValid

theorem ptrRoom (e : Loaded c l p s) (ok : fitsSlot idx) :
    inside (regionAt c p idx) (resultPtr c p idx) 32 := by
  cases idx with
  | none => exact inside_offset e.native.eventsValid (d := 8) (show 8+32 ≤ 40 by decide) (by decide)
  | some n =>
    have lt := ok n rfl
    change inside (c.context p) (plus (c.physical p.arg) (16+40*n) + BitVec.ofNat 64 8) 32
    rw [Bind.plus_add]
    exact inside_offset e.contextValid (d := 16+40*n+8) (by change _ ≤ 176;omega) (by decide)

theorem ptrFree (e : Loaded c l p s) {x : Address} (hit : (regionAt c p idx).Contains x) :
    ¬ c.childProtected x.toNat := by
  rintro (bad|⟨y,hy,eq⟩)
  · cases idx
    · exact e.native.writable _ hit bad
    · exact (e.contextBacking _ hit).2 bad
  · have stack : c.frame.Contains x := (BitVec.eq_of_toNat_eq eq).symm ▸ hy
    cases idx
    · exact e.native.apart x hit stack
    · exact e.contextFrame x hit stack

theorem decodeEntry {cl : Load .linuxRV} (e : Loaded c l p s)
    (h : DecoderEntry c p s w env idx t) (bind : Binding cl p (.decode w.address.family idx) .decode)
    (platform : StableOrdinaryRAM t (c.snapshot t) c.childProtected c.scope) :
    ShellAddress.RISCV64.Admitted cl ⟨decoder c p t w.address.family idx platform,w.address.family⟩ := by
  have g := e.geometry
  have ext := Bind.decodeRegions g e.decodeText (stackAlign g) h.fit w.address.family
  have inp : inside (p.stack .bind .linuxRV) (decodeBuffers .linuxRV p idx).input 32 := Bind.outputRoom g
  have top := Nat.lt_of_le_of_lt inp.2 (show (p.stack .bind .linuxRV).base.toNat +
      (p.stack .bind .linuxRV).size < 2^64 by rw [g.stack_nat];exact p.sp.isLt)
  have ofit : (resultPtr c p idx).toNat + 32 ≤ 2^64 :=
    Nat.le_trans (ptrRoom e h.fit).2 (validAt e idx)
  have ret : Sail.BitVec.access (resume .linuxRV p (.decode w.address.family idx)) 0 = 0#1 := by
    cases idx
    · exact e.alignedCode 302 (by decide)
    · exact e.alignedCode 278 (by decide)
  have al : (p.frame .bind .linuxRV).toNat % 16 = 0 := by
    rw [g.frame_nat]
    have align : p.sp.toNat%16 = 0 := g.align
    change (p.sp.toNat-160)%16 = 0
    omega
  refine ⟨Bind.decodePlacement g e.decodeText bind _ (Bind.decodeTarget bind).symm rfl,?_,e.decodeAlign,ofit⟩
  have f := h.stable
  refine ⟨ext,h.pc,h.input,h.output,h.sp,h.ret,al,
    ret,e.decodeText.code,?_,
    (f.controls _ (by decide)).trans e.misa,(f.controls _ (by decide)).trans e.supervisor,
    (f.controls _ (by decide)).trans e.machine,(f.controls _ (by decide)).trans e.privilege,
    ?_,e.mode t f,?_,?_,?_,?_,?_,?_⟩
  · have family := congrArg (fun x : Word => x.setWidth 16) h.data.header
    change mappedBytes (c.snapshot t) (decodeBuffers .linuxRV p idx).input 2 = _
    simpa [BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le] using family
  · obtain ⟨bits,reg,clear⟩ := e.mstatus
    exact ⟨bits,(f.controls _ (by decide)).trans reg,clear⟩
  · exact fun i hi => (e.decodeFetch _ f i hi).1
  · intro i hi
    have ok := (e.decodeFetch _ f i hi).2
    exact ⟨ok.1,ok.2.1,ok.2.2.1⟩
  · exact fun i hi => (e.decodeFetch _ f i hi).2.2.2.2
  · intro j width hit
    have limits : j+width ≤ 32 ∧ (width = 2 ∨ width = 4 ∨ width = 8) ∧ j%width = 0 := by
      split at hit <;> simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
        or_false,Prod.mk.injEq] at hit
      · rcases hit with eq|eq|eq <;> obtain ⟨rfl,rfl⟩ := eq <;> decide
      · rcases hit with eq|eq|eq|eq <;> obtain ⟨rfl,rfl⟩ := eq <;> decide
    have sub := Bind.subroom inp top j width limits.1
    have start := ext.inputExtent.1
    have eq := Quic.HeapAlloc.Registered.offset_nat
      (r := Region.mk (decodeBuffers .linuxRV p idx).input 32) (Nat.le_of_lt top)
      (d := j) (w := width) limits.1 (by omega)
    change (plus (decodeBuffers .linuxRV p idx).input j).toNat = (decodeBuffers .linuxRV p idx).input.toNat+j at eq
    apply e.decodeRead t f _ _ sub limits.2.1
    · rw [eq]
      change ((decodeBuffers .linuxRV p idx).input.toNat + j)%width = 0
      rcases limits.2.1 with rfl|rfl|rfl <;> omega
    · rw [eq];exact Nat.le_add_right (decodeBuffers .linuxRV p idx).input.toNat _
  · intro u fr j width hit
    have limits : j+width ≤ 32 ∧ width ∈ [4,8] ∧ (24+j)%width = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
    have div := limits.2.1
    simp at div
    have ok := h.fit
    cases idx with
    | none =>
      have grant := e.decodeWrite t f u fr (8+j) width (by omega) limits.2.1
        (by rcases div with rfl|rfl <;> omega)
      rw [← Bind.plus_add,← Bind.plus_add] at grant
      exact grant
    | some n =>
      have lt := ok n rfl
      have grant := e.publishWrite t f u fr (16+40*n+8+j) width (by omega) limits.2.1
        (by rcases div with rfl|rfl <;> omega)
      rw [← Bind.plus_add _ _ j,← Bind.plus_add _ _ j,← Bind.plus_add _ _ 8,← Bind.plus_add _ _ 8] at grant
      exact grant
  · intro x hx
    exact ptrFree e (Bind.withinRegion (validAt e idx) (ptrRoom e h.fit) hx)

end Quic.ShellUDP.Bind.RISCV64.BindProof
