import Proofs.QuicFrameAckRISCV64Decode

noncomputable section
namespace Quic.FrameAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 48000000

inductive Encoding where
  | small (word : BitVec 16)
  | full (word : BitVec 32)
  deriving DecidableEq

def encoding (off : Nat) : Encoding :=
  if isRVC (halfword off) then .small (halfword off)
  else .full (halfword (off + 2) ++ halfword off)

def Accepted (s : RAMMachine) : Encoding → Prop
  | .small bits => ∃ op, (encdec_compressed_backwards bits).run s = .ok op s ∧ supported op = true
  | .full bits => ∃ op, (encdec_backwards bits).run s = .ok op s ∧ supported op = true

variable (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)

private def dictionary : List Encoding :=
  [.small 0x7151,.small 0xe006,.small 0xe422,.small 0xe826,
   .small 0xec4a,.small 0xf04e,.small 0xf452,.small 0xf856,
   .small 0xfc5a,.small 0xe0de,.small 0xe4e2,.small 0xe8e6,
   .small 0xecea,.small 0xf0ee,.small 0x8caa,.small 0x8d36,
   .small 0x6184,.small 0x94e6,.full 0x0085ba03,.full 0x0105b283,
   .full 0x065d3023,.full 0x060d3423,.full 0x0205b983,.small 0x99b2,
   .small 0xf1ba,.small 0xf5b2,.full 0x08000a93,.small 0x9aea,
   .small 0x8532,.small 0x05e1,.full 0x040d0613,.full 0xee5ff0ef,
   .full 0x18051d63,.small 0x792e,.full 0x058d3283,.small 0x9916,
   .small 0x85d2,.small 0xf92e,.small 0x1908,.small 0x192c,
   .full 0xbedfb0ef,.small 0x756a,.small 0x9526,.full 0x00853303,
   .full 0x040d3283,.full 0x1662f663,.full 0x050d3b03,.full 0x048d3283,
   .full 0x7ff48f93,.full 0x029fb303,.full 0x006293b3,.full 0x0063de33,
   .full 0x01c28363,.small 0x53fd,.full 0x047d3c23,.small 0x854a,
   .small 0x85ce,.full 0x04b57463,.small 0xe92a,.full 0x40a586b3,
   .small 0x4721,.full 0x00d77363,.small 0x86ba,.small 0xfcb6,
   .small 0x1898,.small 0x4781,.full 0x00f50833,.full 0x00084803,
   .full 0x00f708b3,.full 0x01088023,.small 0x0785,.full 0xfed7e7e3,
   .small 0x853a,.full 0x00870593,.full 0x01070613,.full 0x9faf40ef,
   .small 0xe511,.small 0x660a,.small 0x65aa,.small 0x654a,
   .small 0x9532,.small 0xa019,.small 0x4501,.small 0x4581,
   .full 0x10050063,.small 0x892a,.full 0x0eb2e463,.full 0x40b28bb3,
   .full 0x017ab023,.full 0x005ab423,.small 0x4c05,.full 0x080b0463,
   .full 0x04b57363,.small 0xf12a,.small 0x4741,.small 0xe136,
   .full 0x01070593,.full 0x01870613,.full 0xd2bff0ef,.small 0xe509,
   .small 0x656a,.small 0x760a,.small 0xa011,.small 0xc951,
   .small 0x62aa,.small 0x634a,.full 0x00228393,.full 0x067bed63,
   .full 0x407b8e33,.full 0x066e6963,.full 0x406e0bb3,.full 0x2fb00e93,
   .full 0x07dc7363,.full 0x004c1e93,.small 0x9ed6,.full 0x017eb023,
   .full 0x01ceb423,.small 0x0c05,.small 0x1b7d,.small 0xbfad,
   .full 0x060d3283,.small 0x430d,.full 0x02629163,.small 0x752e,
   .full 0x40a902b3,.full 0x40a98333,.small 0xf896,.small 0xfc9a,
   .small 0x188c,.small 0x0110,.full 0xd87ff0ef,.small 0xed15,
   .small 0x62ea,.small 0x018c,.full 0x419482b3,.full 0x0055b023,
   .full 0x0145b423,.full 0x0185b823,.full 0x0055bc23,.small 0x8566,
   .small 0x8656,.full 0xf7cfc0ef,.small 0xa021,.small 0x459d,
   .small 0x45a9,.small 0x732e,.full 0x406902b3,.small 0x4281,
   .small 0x730e,.full 0x00533023,.full 0x00b33423,.small 0x6082,
   .small 0x6422,.small 0x64c2,.small 0x6962,.small 0x7982,
   .small 0x7a22,.small 0x7ac2,.small 0x7b62,.small 0x6b86,
   .small 0x6c26,.small 0x6cc6,.small 0x6d66,.small 0x7d86,
   .small 0x616d,.small 0x8082]

private def certified (s : RAMMachine)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    List {bits : Encoding // Accepted s bits} :=
  [⟨.small 0x7151, decode_7151 s zca⟩,
   ⟨.small 0xe006, decode_e006 s zca⟩,
   ⟨.small 0xe422, decode_e422 s zca⟩,
   ⟨.small 0xe826, decode_e826 s zca⟩,
   ⟨.small 0xec4a, decode_ec4a s zca⟩,
   ⟨.small 0xf04e, decode_f04e s zca⟩,
   ⟨.small 0xf452, decode_f452 s zca⟩,
   ⟨.small 0xf856, decode_f856 s zca⟩,
   ⟨.small 0xfc5a, decode_fc5a s zca⟩,
   ⟨.small 0xe0de, decode_e0de s zca⟩,
   ⟨.small 0xe4e2, decode_e4e2 s zca⟩,
   ⟨.small 0xe8e6, decode_e8e6 s zca⟩,
   ⟨.small 0xecea, decode_ecea s zca⟩,
   ⟨.small 0xf0ee, decode_f0ee s zca⟩,
   ⟨.small 0x8caa, decode_8caa s zca⟩,
   ⟨.small 0x8d36, decode_8d36 s zca⟩,
   ⟨.small 0x6184, decode_6184 s zca⟩,
   ⟨.small 0x94e6, decode_94e6 s zca⟩,
   ⟨.full 0x0085ba03, decode_0085ba03 s cfi⟩,
   ⟨.full 0x0105b283, decode_0105b283 s cfi⟩,
   ⟨.full 0x065d3023, decode_065d3023 s cfi⟩,
   ⟨.full 0x060d3423, decode_060d3423 s cfi⟩,
   ⟨.full 0x0205b983, decode_0205b983 s cfi⟩,
   ⟨.small 0x99b2, decode_99b2 s zca⟩,
   ⟨.small 0xf1ba, decode_f1ba s zca⟩,
   ⟨.small 0xf5b2, decode_f5b2 s zca⟩,
   ⟨.full 0x08000a93, decode_08000a93 s cfi⟩,
   ⟨.small 0x9aea, decode_9aea s zca⟩,
   ⟨.small 0x8532, decode_8532 s zca⟩,
   ⟨.small 0x05e1, decode_05e1 s zca⟩,
   ⟨.full 0x040d0613, decode_040d0613 s cfi⟩,
   ⟨.full 0xee5ff0ef, decode_ee5ff0ef s cfi⟩,
   ⟨.full 0x18051d63, decode_18051d63 s cfi⟩,
   ⟨.small 0x792e, decode_792e s zca⟩,
   ⟨.full 0x058d3283, decode_058d3283 s cfi⟩,
   ⟨.small 0x9916, decode_9916 s zca⟩,
   ⟨.small 0x85d2, decode_85d2 s zca⟩,
   ⟨.small 0xf92e, decode_f92e s zca⟩,
   ⟨.small 0x1908, decode_1908 s zca⟩,
   ⟨.small 0x192c, decode_192c s zca⟩,
   ⟨.full 0xbedfb0ef, decode_bedfb0ef s cfi⟩,
   ⟨.small 0x756a, decode_756a s zca⟩,
   ⟨.small 0x9526, decode_9526 s zca⟩,
   ⟨.full 0x00853303, decode_00853303 s cfi⟩,
   ⟨.full 0x040d3283, decode_040d3283 s cfi⟩,
   ⟨.full 0x1662f663, decode_1662f663 s cfi⟩,
   ⟨.full 0x050d3b03, decode_050d3b03 s cfi⟩,
   ⟨.full 0x048d3283, decode_048d3283 s cfi⟩,
   ⟨.full 0x7ff48f93, decode_7ff48f93 s cfi⟩,
   ⟨.full 0x029fb303, decode_029fb303 s cfi⟩,
   ⟨.full 0x006293b3, decode_006293b3 s cfi⟩,
   ⟨.full 0x0063de33, decode_0063de33 s cfi⟩,
   ⟨.full 0x01c28363, decode_01c28363 s cfi⟩,
   ⟨.small 0x53fd, decode_53fd s zca⟩,
   ⟨.full 0x047d3c23, decode_047d3c23 s cfi⟩,
   ⟨.small 0x854a, decode_854a s zca⟩,
   ⟨.small 0x85ce, decode_85ce s zca⟩,
   ⟨.full 0x04b57463, decode_04b57463 s cfi⟩,
   ⟨.small 0xe92a, decode_e92a s zca⟩,
   ⟨.full 0x40a586b3, decode_40a586b3 s cfi⟩,
   ⟨.small 0x4721, decode_4721 s zca⟩,
   ⟨.full 0x00d77363, decode_00d77363 s cfi⟩,
   ⟨.small 0x86ba, decode_86ba s zca⟩,
   ⟨.small 0xfcb6, decode_fcb6 s zca⟩,
   ⟨.small 0x1898, decode_1898 s zca⟩,
   ⟨.small 0x4781, decode_4781 s zca⟩,
   ⟨.full 0x00f50833, decode_00f50833 s cfi⟩,
   ⟨.full 0x00084803, decode_00084803 s cfi⟩,
   ⟨.full 0x00f708b3, decode_00f708b3 s cfi⟩,
   ⟨.full 0x01088023, decode_01088023 s cfi⟩,
   ⟨.small 0x0785, decode_0785 s zca⟩,
   ⟨.full 0xfed7e7e3, decode_fed7e7e3 s cfi⟩,
   ⟨.small 0x853a, decode_853a s zca⟩,
   ⟨.full 0x00870593, decode_00870593 s cfi⟩,
   ⟨.full 0x01070613, decode_01070613 s cfi⟩,
   ⟨.full 0x9faf40ef, decode_9faf40ef s cfi⟩,
   ⟨.small 0xe511, decode_e511 s zca⟩,
   ⟨.small 0x660a, decode_660a s zca⟩,
   ⟨.small 0x65aa, decode_65aa s zca⟩,
   ⟨.small 0x654a, decode_654a s zca⟩,
   ⟨.small 0x9532, decode_9532 s zca⟩,
   ⟨.small 0xa019, decode_a019 s zca⟩,
   ⟨.small 0x4501, decode_4501 s zca⟩,
   ⟨.small 0x4581, decode_4581 s zca⟩,
   ⟨.full 0x10050063, decode_10050063 s cfi⟩,
   ⟨.small 0x892a, decode_892a s zca⟩,
   ⟨.full 0x0eb2e463, decode_0eb2e463 s cfi⟩,
   ⟨.full 0x40b28bb3, decode_40b28bb3 s cfi⟩,
   ⟨.full 0x017ab023, decode_017ab023 s cfi⟩,
   ⟨.full 0x005ab423, decode_005ab423 s cfi⟩,
   ⟨.small 0x4c05, decode_4c05 s zca⟩,
   ⟨.full 0x080b0463, decode_080b0463 s cfi⟩,
   ⟨.full 0x04b57363, decode_04b57363 s cfi⟩,
   ⟨.small 0xf12a, decode_f12a s zca⟩,
   ⟨.small 0x4741, decode_4741 s zca⟩,
   ⟨.small 0xe136, decode_e136 s zca⟩,
   ⟨.full 0x01070593, decode_01070593 s cfi⟩,
   ⟨.full 0x01870613, decode_01870613 s cfi⟩,
   ⟨.full 0xd2bff0ef, decode_d2bff0ef s cfi⟩,
   ⟨.small 0xe509, decode_e509 s zca⟩,
   ⟨.small 0x656a, decode_656a s zca⟩,
   ⟨.small 0x760a, decode_760a s zca⟩,
   ⟨.small 0xa011, decode_a011 s zca⟩,
   ⟨.small 0xc951, decode_c951 s zca⟩,
   ⟨.small 0x62aa, decode_62aa s zca⟩,
   ⟨.small 0x634a, decode_634a s zca⟩,
   ⟨.full 0x00228393, decode_00228393 s cfi⟩,
   ⟨.full 0x067bed63, decode_067bed63 s cfi⟩,
   ⟨.full 0x407b8e33, decode_407b8e33 s cfi⟩,
   ⟨.full 0x066e6963, decode_066e6963 s cfi⟩,
   ⟨.full 0x406e0bb3, decode_406e0bb3 s cfi⟩,
   ⟨.full 0x2fb00e93, decode_2fb00e93 s cfi⟩,
   ⟨.full 0x07dc7363, decode_07dc7363 s cfi⟩,
   ⟨.full 0x004c1e93, decode_004c1e93 s cfi⟩,
   ⟨.small 0x9ed6, decode_9ed6 s zca⟩,
   ⟨.full 0x017eb023, decode_017eb023 s cfi⟩,
   ⟨.full 0x01ceb423, decode_01ceb423 s cfi⟩,
   ⟨.small 0x0c05, decode_0c05 s zca⟩,
   ⟨.small 0x1b7d, decode_1b7d s zca⟩,
   ⟨.small 0xbfad, decode_bfad s zca⟩,
   ⟨.full 0x060d3283, decode_060d3283 s cfi⟩,
   ⟨.small 0x430d, decode_430d s zca⟩,
   ⟨.full 0x02629163, decode_02629163 s cfi⟩,
   ⟨.small 0x752e, decode_752e s zca⟩,
   ⟨.full 0x40a902b3, decode_40a902b3 s cfi⟩,
   ⟨.full 0x40a98333, decode_40a98333 s cfi⟩,
   ⟨.small 0xf896, decode_f896 s zca⟩,
   ⟨.small 0xfc9a, decode_fc9a s zca⟩,
   ⟨.small 0x188c, decode_188c s zca⟩,
   ⟨.small 0x0110, decode_0110 s zca⟩,
   ⟨.full 0xd87ff0ef, decode_d87ff0ef s cfi⟩,
   ⟨.small 0xed15, decode_ed15 s zca⟩,
   ⟨.small 0x62ea, decode_62ea s zca⟩,
   ⟨.small 0x018c, decode_018c s zca⟩,
   ⟨.full 0x419482b3, decode_419482b3 s cfi⟩,
   ⟨.full 0x0055b023, decode_0055b023 s cfi⟩,
   ⟨.full 0x0145b423, decode_0145b423 s cfi⟩,
   ⟨.full 0x0185b823, decode_0185b823 s cfi⟩,
   ⟨.full 0x0055bc23, decode_0055bc23 s cfi⟩,
   ⟨.small 0x8566, decode_8566 s zca⟩,
   ⟨.small 0x8656, decode_8656 s zca⟩,
   ⟨.full 0xf7cfc0ef, decode_f7cfc0ef s cfi⟩,
   ⟨.small 0xa021, decode_a021 s zca⟩,
   ⟨.small 0x459d, decode_459d s zca⟩,
   ⟨.small 0x45a9, decode_45a9 s zca⟩,
   ⟨.small 0x732e, decode_732e s zca⟩,
   ⟨.full 0x406902b3, decode_406902b3 s cfi⟩,
   ⟨.small 0x4281, decode_4281 s zca⟩,
   ⟨.small 0x730e, decode_730e s zca⟩,
   ⟨.full 0x00533023, decode_00533023 s cfi⟩,
   ⟨.full 0x00b33423, decode_00b33423 s cfi⟩,
   ⟨.small 0x6082, decode_6082 s zca⟩,
   ⟨.small 0x6422, decode_6422 s zca⟩,
   ⟨.small 0x64c2, decode_64c2 s zca⟩,
   ⟨.small 0x6962, decode_6962 s zca⟩,
   ⟨.small 0x7982, decode_7982 s zca⟩,
   ⟨.small 0x7a22, decode_7a22 s zca⟩,
   ⟨.small 0x7ac2, decode_7ac2 s zca⟩,
   ⟨.small 0x7b62, decode_7b62 s zca⟩,
   ⟨.small 0x6b86, decode_6b86 s zca⟩,
   ⟨.small 0x6c26, decode_6c26 s zca⟩,
   ⟨.small 0x6cc6, decode_6cc6 s zca⟩,
   ⟨.small 0x6d66, decode_6d66 s zca⟩,
   ⟨.small 0x7d86, decode_7d86 s zca⟩,
   ⟨.small 0x616d, decode_616d s zca⟩,
   ⟨.small 0x8082, decode_8082 s zca⟩]

theorem coverage :
    ∀ off ∈ rvSites, encoding off ∈ dictionary ∧ off % 2 = 0 ∧
      off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length := by
  have test : (rvSites.all fun off =>
      decide (encoding off ∈ dictionary ∧ off % 2 = 0 ∧
        off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length)) = true := by decide +kernel
  intro off h
  exact of_decide_eq_true (List.all_eq_true.mp test off h)

include zca cfi in
theorem decoded {off : Nat} (h : off ∈ rvSites) :
    Accepted s (encoding off) ∧ off % 2 = 0 ∧ off + (if off % 4 = 2 ∧ isRVC (halfword off) then 2 else 4) ≤ (fetchImage .linuxRV).length := by
  obtain ⟨mem,even,fit⟩ := coverage off h
  have table : (certified s zca cfi).map Subtype.val = dictionary := by rfl
  rw [← table] at mem
  obtain ⟨item,_,eq⟩ := List.mem_map.mp mem
  exact ⟨eq ▸ item.property, even, fit⟩

end Quic.FrameAck.RISCV64
