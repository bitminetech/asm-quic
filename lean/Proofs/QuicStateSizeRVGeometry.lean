import Proofs.QuicStateSizeRVCall
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Layout.RISCV64 (byteAt)
open Quic.StateSize.Registered hiding stackBase

theorem inside {r : Region} (valid : r.Valid) {d : Nat} (fit : d < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 d) := by
  have nat := offset_nat valid (d := d) (w := 1) fit (by decide)
  simp only [Region.Contains,nat]
  omega

theorem frame (e : Entry c n) (h : AtLayout c n s) (v : Address)
    (out : ¬ ((buffers c).stack .linuxRV).Contains v) :
    mapped c s v = mapped c c.entry v := by
  unfold mapped
  rw [h.ok.frame _ (fun hit => out (e.uniqueStack v hit)) (fun bad => by cases bad)]

theorem configuration (e : Entry c n) (h : AtLayout c n s) :
    Quic.Layout.Registered.configOffsets.map
      (Quic.Layout.readWord (byteAt (subContext c s) c.ctx)) =
    Quic.Layout.Registered.configOffsets.map (Quic.Layout.readWord (cfg c)) := by
  apply List.map_congr_left
  intro i hi
  have lim : ∀ i ∈ Quic.Layout.Registered.configOffsets, i + 8 ≤ 192 := by decide +kernel
  unfold Quic.Layout.readWord
  apply congrArg EthLib.Base.ByteOrder.ofLE
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn,byteAt,cfg]
  apply congrArg UInt8.ofBitVec
  apply frame e h
  intro hit
  exact e.geometry.stackApart _ (by exact List.mem_cons_self) _ hit
    (inside e.geometry.inputValid (by change i + j < 192; have := lim i hi; omega))

def rawWord (v : Address) :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 8 => UInt8.ofBitVec ((v >>> (8 * i.val)).setWidth 8))

theorem word (e : Entry c n) (d : Nat) (hd : d + 8 ≤ 160) {w : Address}
    (held : Holds s (c.physicalStack + BitVec.ofNat 64 d) w) :
    Quic.Layout.readWord (byteAt (subContext c s) (stackBase c + BitVec.ofNat 64 d)) 0 = rawWord w := by
  unfold Quic.Layout.readWord rawWord
  apply congrArg EthLib.Base.ByteOrder.ofLE
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn,byteAt,Nat.zero_add]
  change UInt8.ofBitVec (mapped c s (stackBase c + BitVec.ofNat 64 d + BitVec.ofNat 64 i)) = _
  unfold mapped
  rw [BitVec.add_assoc,← BitVec.ofNat_add,e.stackMap _ (by omega),
    BitVec.ofNat_add,← BitVec.add_assoc,held i hi]
  rfl

theorem keyCorrect (e : Entry c n) (h : AtLayout c n s) :
    Quic.Layout.RISCV64.key (subContext c s) = childKey .linuxRV (buffers c) (cfg c) := by
  let x := subContext c s
  have len : Quic.Layout.readWord (byteAt x x.extentPtr) 0 = 192 :=
    (word e 112 (by decide) h.len).trans (by decide +kernel)
  have out : Quic.Layout.readWord (byteAt x x.extentPtr) 8 = 32 := by
    have eq : Quic.Layout.readWord (byteAt x x.extentPtr) 8 =
        Quic.Layout.readWord (byteAt x (stackBase c + 120)) 0 := by
      rw [Quic.Layout.RISCV64.mappedWord,Quic.Layout.RISCV64.mappedWord]
      have ptr : x.extentPtr = stackBase c + 112 := rfl
      rw [ptr,BitVec.add_assoc,show (stackBase c+120) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _]
      rfl
    exact eq.trans ((word e 120 (by decide) h.size).trans (by decide +kernel))
  change Quic.Layout.RISCV64.key x = _
  simp only [Quic.Layout.RISCV64.key,Quic.Layout.Registered.publicView,len,out]
  have key : Quic.Layout.Registered.configOffsets.map (Quic.Layout.readWord (byteAt x x.configPtr)) =
    Quic.Layout.Registered.configOffsets.map (Quic.Layout.readWord (cfg c)) := configuration e h
  rw [if_pos (by decide),key]
  have plus : x.outputPtr = x.extentPtr+16 := by
    change stackBase c+128 = stackBase c+112+16
    rw [BitVec.add_assoc]; rfl
  rw [plus]
  rfl

theorem layoutLink (e : Entry c n) (h : AtLayout c n s) :
    Quic.Layout.Registered.LinkedCall .linuxRV c.child (mapped c s)
      (fun address n => ∀ i, i < n → c.executable (address + BitVec.ofNat 64 i))
      ⟨stackBase c + 128,32⟩ := by
  obtain ⟨target,site,mem,pos,valid,exe,sep,img⟩ := e.setup
  refine ⟨target,site,mem,pos,valid,exe,sep,?_⟩
  intro i hi
  refine (frame e h _ ?_).trans (img i hi)
  intro hit
  have len : site.setup.length = 30 ∧ (site.setup ++ site.call ++ site.continuation).length = 36 := by
    rw [e.dispatch.nested,e.dispatch.symbol] at pos
    simp only [Quic.Layout.Registered.incoming,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact False.elim ((by decide +kernel : ¬ _) pos)
  rw [(locations e).2,len.1] at hit
  rw [len.2] at hi
  have loc : c.base+52-BitVec.ofNat 64 30 + BitVec.ofNat 64 i =
      c.base + BitVec.ofNat 64 (22 + i) := by rw [BitVec.ofNat_add]; bv_omega
  rw [loc] at hit
  exact e.geometry.stackApart ((buffers c).code .linuxRV) (by simp) _ hit
    (inside e.geometry.codeValid (by change 22 + i < 96; omega))

end Quic.StateSize.RISCV64
